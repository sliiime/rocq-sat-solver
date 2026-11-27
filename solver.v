From Stdlib Require Import Strings.String.
From Stdlib Require Import List.
Import ListNotations.


Open Scope string_scope.
Open Scope list_scope.

Inductive form := 
 | var    : string -> form
 | ttrue  : form
 | ffalse : form
 | conj   : form -> form -> form 
 | disj   : form -> form -> form 
 | impl   : form -> form -> form
 | neg    : form -> form.

Notation "'T'"   := ttrue  (at level 70).
Notation "'F'"   := ffalse (at level 70).
Notation "x 'v' y" := (disj x y) (at level 85).
Notation "x 'n' y" := (conj x y)  (at level 80).
Notation "? x"     := (var x) (at level 70).
Notation "~~ x"    := (neg x) (at level 75).
Notation "x --> y" := (impl x y) (at level 100). 

Notation "x |> f"  := (f x) (at level 40, left associativity, only parsing).


Definition ordered_opts {A : Type} (o o' : option A) : option A :=
match o with 
| None => o'
| some => some
end.

Definition true_or_false  : form :=  T v F.
Definition true_and_false : form :=  T n F.
Definition impl_example : form := true_or_false --> true_and_false.
Definition neg_example : form := ~~ impl_example.
Definition var_example : form := ?"x" --> ?"x"  v ?"y".

Definition valuation := string -> bool.
Definition empty_valuation : string -> bool := fun x => false.
Definition override (vn : string) (valn : valuation) : string -> bool := fun x => if String.eqb vn x then true else valn x.

Fixpoint interp (valn : valuation) (f : form) : bool :=
 match f with 
  | T   => true
  | F   => false
  | ? x => valn x 
  | x v y => (interp valn x) || (interp valn y)
  | x n y => (interp valn x) && (interp valn y)
  | ~~ x  => negb (interp valn x)
  | x --> y => if interp valn x then interp valn y else true
end.

Definition satisfiable (f : form) : Prop := 
exists valn : valuation, interp valn f = true.

Fixpoint vars_of_form (f : form) : list string :=
let aux (f : form) : list string :=
 match f with 
  | T                       => [] 
  | F                       => []
  | ? x                     => [x]
  | x v y   => (vars_of_form x) ++ (vars_of_form y)
  | x n y   => (vars_of_form x) ++ (vars_of_form y)
  | x --> y => (vars_of_form x) ++ (vars_of_form y)
  | ~~ x                    => vars_of_form x
 end  
in f |> aux |> (List.nodup string_dec).

Fixpoint enumerate (f : form) (vars : list string) (valn : valuation) : option valuation := 
 match interp valn f with 
 | true  => Some valn
 | false => match vars with 
            | [] => None
            | h :: t => ordered_opts (enumerate f t valn) 
                                     (enumerate f t (override h valn))
            end
 end.

Definition find_valuation (f : form) : option valuation := 
let vars := vars_of_form f in 
enumerate f vars empty_valuation. 

Definition solver (f : form) : bool := 
match find_valuation f with 
 | Some _ => true
 | None   => false
end.

Example solvable1 : solver (? "x" --> ? "y" v ~~ ? "x") = true.
Proof. reflexivity. Qed.

Example solvable2 : solver ((? "x" v ? "y") n (~~ ? "x" v ? "y") n ( ? "x" v ~~ ? "y")) = true.
Proof. reflexivity. Qed.

Example unsolvable1 : solver ((? "x" v ? "y") n (~~ ? "x" v ? "y") n ( ? "x" v ~~ ? "y") n ( ~~ ? "x" v ~~ ? "y")) = false.
Proof. reflexivity. Qed.

Example unsolvable2 : solver ((? "x" --> ? "y") n ? "x" n ~~ ? "y") = false.
Proof. reflexivity. Qed.

(*
   Intermediate lemma used to prove that solver is sound.
   Induction is used on the list of variables that are used in the expression. 
*)

Lemma enumerate_sound : forall f vs valn valn', enumerate f vs valn = Some valn' -> interp valn' f = true.
Proof.
intros f vs. generalize dependent f. induction vs; intros f valn valn' H.
- simpl. destruct (interp valn f) as [] eqn:eq1.
 -- simpl in H. destruct (interp valn f) as [] eqn:eq2.
  --- injection H as H'. rewrite <- H'. apply eq2.
  --- discriminate.
 -- simpl in H. destruct (interp valn f) as [] eqn:eq2.
  --- discriminate.
  --- discriminate.
- simpl in H. destruct (interp valn f) as [] eqn:eq2.
 -- injection H as H'. rewrite <- H'. apply eq2.
 -- unfold ordered_opts in H. destruct (enumerate f vs valn) as [] eqn:eq3.
  --- injection H as H'. rewrite <- H'. apply IHvs in eq3. apply eq3.
  --- apply IHvs in H. apply H.
Qed. 

Lemma find_valuation_sound : forall f v', find_valuation f = Some v' -> interp v' f = true.
intros.
unfold find_valuation in H. apply enumerate_sound in H. apply H.
Qed.

Lemma solver_sound : forall f, solver f = true -> satisfiable f.
Proof.
intros f H.
unfold solver in H. destruct (find_valuation f) as [] eqn:eq1.
 - unfold find_valuation in eq1. apply enumerate_sound in eq1. unfold satisfiable. eexists. apply eq1.
 - discriminate.
Qed.

(* A slightly extended optimiser compared to the one described in the assignment. 
   Recursively 'optimizes' each sub-formula before optimizing the formula itself. 
*)

Fixpoint optimise (f : form) : form :=
match f with
| T => T
| F => F
| ? x => ? x
| x v y => match (optimise x, optimise y) with
           | (T, _) | (_, T) => T
           | (F, F)          => F
           | (x', y')        => x' v y'
           end
| x n y => match (optimise x, optimise y) with
           | (T, T) => T
           | (F, F) => F
           | (x', y') => x' n y'
           end
| ~~ x  => match optimise x with 
           | T => F
           | F => T
           | x' => ~~ x'
           end
| x --> y => match (optimise x, optimise y) with
             | (_, T) => T
             | (T, F) => F
             | (x', y') => x' --> y'
             end
end.

From Stdlib Require Import Bool.

(* Proof that a formula and its optimised counterpart have the same truth value under all interpretations. *)
Lemma optimise_sound : forall f v', interp v' (optimise f) = interp v' f.
Proof.
induction f; intro v'.
- simpl. reflexivity.
- simpl. reflexivity.
- simpl. reflexivity.
- simpl. destruct (optimise f1); destruct (optimise f2); simpl; 
  simpl in IHf1; simpl in IHf2; specialize (IHf1 v'); specialize (IHf2 v'); 
  try rewrite <- IHf1; try rewrite <- IHf2; simpl; try reflexivity.
- simpl. destruct (optimise f1); destruct (optimise f2); simpl; 
  simpl in IHf1; simpl in IHf2; specialize (IHf1 v'); specialize (IHf2 v'); 
  try rewrite <- IHf1; try rewrite <- IHf2; simpl; try rewrite orb_true_r; try reflexivity.
- simpl. destruct (optimise f1); destruct (optimise f2); simpl; 
  simpl in IHf1; simpl in IHf2; specialize (IHf1 v'); specialize (IHf2 v'); 
  try rewrite <- IHf1; try rewrite <- IHf2; simpl; try reflexivity.
  -- destruct (v' s); reflexivity.
  -- destruct (interp v' f3 && interp v' f4); reflexivity.
  -- destruct (interp v' f3 || interp v' f4); reflexivity.
  -- destruct (if interp v' f3 then interp v' f4 else true); reflexivity.
  -- destruct (negb (interp v' f)); reflexivity.
- simpl. destruct (optimise f); simpl; simpl in IHf; specialize (IHf v'); rewrite <- IHf; simpl; reflexivity.
Qed.

(*
Inductive valuation : (string -> bool) :

 | empty_valn      : valuation (fun x => false)
 | true_in_valn    : forall v' s f, In s (vars_of_form f) ->
                     valuation (fun x => if string.eqb x s then true else (v' s))
*)

Lemma nodup_empty_impl_arg_empty : forall l, nodup string_dec l = [] -> l = [].
Proof.
intros l H.
induction l.
- reflexivity.
- simpl in H. destruct (in_dec string_dec a l).
 -- apply IHl in H. rewrite H in i. unfold In in i. exfalso. assumption.
 -- discriminate.
Qed.

Lemma vars_conj_empty : forall f1 f2, vars_of_form (f1 n f2) = [] -> vars_of_form f1 = [] /\ vars_of_form f2 = [].
Proof.
intros f1 f2 H. simpl in H. apply nodup_empty_impl_arg_empty in H. destruct (vars_of_form f1); destruct (vars_of_form f2); try (split; reflexivity); discriminate.
Qed.

Lemma vars_disj_empty : forall f1 f2, vars_of_form (f1 v f2) = [] -> vars_of_form f1 = [] /\ vars_of_form f2 = []. 
Proof.
intros f1 f2 H. simpl in H. apply nodup_empty_impl_arg_empty in H. destruct (vars_of_form f1); destruct (vars_of_form f2); try (split; reflexivity); discriminate.
Qed.

Lemma vars_neg_empty : forall f, vars_of_form (~~ f) = [] -> vars_of_form f = [].
Proof.
intros f H. simpl in H. apply nodup_empty_impl_arg_empty in H. assumption.
Qed.

Lemma vars_impl_empty : forall f1 f2, vars_of_form (f1 --> f2) = [] -> vars_of_form f1 = [] /\ vars_of_form f2 = [].
Proof.
intros f1 f2 H.
simpl in H. apply nodup_empty_impl_arg_empty in H. destruct (vars_of_form f1); destruct (vars_of_form f2); try ( split; reflexivity); discriminate.
Qed.

Lemma no_vars_impl_empty_valn : forall f v', vars_of_form f = [] -> interp empty_valuation f = interp v' f.
Proof.
intros f v' H.
induction f.
- simpl in H. discriminate.
- simpl. reflexivity.
- simpl. reflexivity.
- simpl. apply vars_conj_empty in H. destruct H as [H_1 H_2]. apply IHf1 in H_1. apply IHf2 in H_2. rewrite H_1. rewrite H_2. reflexivity.
- apply vars_disj_empty in H. destruct H as [H_1 H_2]. simpl. apply IHf1 in H_1. apply IHf2 in H_2. rewrite H_1. rewrite H_2. reflexivity.
- apply vars_impl_empty in H. destruct H as [H_1 H_2]. simpl. apply IHf1 in H_1. rewrite H_1. apply IHf2 in H_2. rewrite H_2. reflexivity.
- simpl. apply vars_neg_empty  in H. apply IHf in H. rewrite H. reflexivity.
Qed.

Lemma no_vars_satisfiable_impl_empty_valn : forall f, (vars_of_form f) = [] -> satisfiable f -> enumerate f (vars_of_form f) empty_valuation = Some empty_valuation.
intros f H1 H2. rewrite H1. induction f.
 - simpl in H1. discriminate.
 - simpl. reflexivity.
 - unfold satisfiable in H2. destruct H2 as [v' H2]. simpl in H2. discriminate.
 - unfold satisfiable in H2. specialize H2 as [v' H2]. simpl in H2. simpl.
   destruct (interp v' f1) as [] eqn:eq1; destruct (interp v' f2) as [] eqn:eq2.
    -- assert (S1: satisfiable f1). {unfold satisfiable. exists (v'). assumption. }
        assert (S2: satisfiable f2). {unfold satisfiable. exists (v'). assumption. }
        apply vars_conj_empty in H1. destruct H1 as [H1_1 H1_2].
        apply IHf1 in H1_1; apply IHf2 in H1_2.
        apply enumerate_sound in H1_1. apply enumerate_sound in H1_2.
        rewrite H1_1. rewrite H1_2. simpl. reflexivity. 1,2,3: assumption. 
    -- discriminate.
    -- discriminate.
    -- discriminate.
- apply vars_disj_empty in H1. destruct H1 as [H1_1 H1_2].
  unfold satisfiable in H2. destruct H2 as [v' H2]. simpl in H2. destruct (interp v' f1) as [] eqn:eq1; destruct (interp v' f2) as [] eqn:eq2.
   -- simpl. assert (S1 : satisfiable f1). {unfold satisfiable. exists (v'). assumption. }
      apply IHf1  in H1_1. apply enumerate_sound in H1_1. rewrite H1_1. simpl. reflexivity. 1: assumption.
   -- simpl. assert (S1 : satisfiable f1). {unfold satisfiable. exists (v'). assumption. }
      apply IHf1  in H1_1. apply enumerate_sound in H1_1. rewrite H1_1. simpl. reflexivity. 1: assumption.
   -- simpl. assert (S1: satisfiable f2). {unfold satisfiable. exists (v'). assumption. }
      apply IHf2 in H1_2. apply enumerate_sound in H1_2. rewrite H1_2. simpl. rewrite orb_true_r. reflexivity. 1: assumption.
   -- discriminate.
- apply vars_impl_empty in H1. destruct H1 as [H1_1 H1_2].  destruct H2 as [v' H2]. destruct (interp v' f1) as [] eqn:eq1.
  --  unfold satisfiable in H2. simpl. simpl in H2. 
     assert (S1: satisfiable f1). {unfold satisfiable. exists (v'). assumption. }
     assert (S2: satisfiable f2). {unfold satisfiable. exists (v'). rewrite eq1 in H2. assumption. }
     apply IHf1 in H1_1. apply enumerate_sound in H1_1. rewrite H1_1.
     apply IHf2 in H1_2. apply enumerate_sound in H1_2. rewrite H1_2. reflexivity. 1,2: assumption.
  -- simpl. assert (H: vars_of_form (f1 --> f2) = []). { simpl. rewrite H1_1. rewrite H1_2. simpl. reflexivity. }
     apply (@no_vars_impl_empty_valn (f1 --> f2) v') in H. rewrite H2 in H. simpl in H. rewrite H. reflexivity.
- simpl. unfold satisfiable in H2. destruct H2 as [v' H2]. apply (@no_vars_impl_empty_valn (~~f) v') in H1. rewrite H2 in H1. simpl in H1. rewrite H1. reflexivity.
Qed.


Lemma true_interp_implies_enumerate_conj : forall f1 f2 v', interp v' (f1 n f2) = true ->
                                           exists v'' v''' vs,  enumerate (f1 n f2) vs v'' = Some v'''.
Proof.
induction f1; 
intros f2 v' H.
- repeat eexists. instantiate (1 := v').  instantiate (1 := v'). instantiate (1 := []). simpl. simpl in H. rewrite H. reflexivity.
- repeat eexists. instantiate (1 := v').  instantiate (1 := v'). instantiate (1 := []). simpl. simpl in H. rewrite H. reflexivity.
- simpl in H. discriminate.
- repeat eexists. instantiate (1 := v').  instantiate (1 := v'). instantiate (1 := []). simpl. simpl in H. rewrite H. reflexivity.
- repeat eexists. instantiate (1 := v').  instantiate (1 := v'). instantiate (1 := []). simpl. simpl in H. rewrite H. reflexivity.
- repeat eexists. instantiate (1 := v').  instantiate (1 := v'). instantiate (1 := []). simpl. simpl in H. rewrite H. reflexivity.
- repeat eexists. instantiate (1 := v').  instantiate (1 := v'). instantiate (1 := []). simpl. simpl in H. rewrite H. reflexivity.
Qed.

Fixpoint suffix_aux (t q : list string) : bool :=
match t, q with 
   | [], [] => true
   | h1 :: t1, h2 :: t2 => if String.eqb h1 h2 then suffix_aux t1 t2 else false
   | _, _ => false
end.

Fixpoint suffix (t q : list string) : bool :=
match q with 
| [] => true
| _ => match t with 
        | h :: t' => if suffix_aux t q then true else suffix t' q
        | [] => false
       end
end.


Example suffix1 : suffix ["a"; "b"; "c"] ["c"] = true.
Proof. simpl. reflexivity. Qed.

Example suffix2: suffix ["p";"i";"n";"e";"a";"p";"p";"l";"e"] ["a";"p";"p";"l";"e"] = true.
Proof. simpl. reflexivity. Qed.

Example suffix3: suffix ["q";"w";"e";"r";"t";"e";"x"] ["r";"t";"e"] = false.
Proof. simpl. reflexivity. Qed.

Fixpoint prefix (t q : list string) : bool :=
match t,q with 
| _, [] => true
| h1 :: t1, h2 :: t2 => if String.eqb h1 h2 then prefix t1 t2 else false
| _, _ => false
end.

Fixpoint list_str_equal (l1 l2 : list string) : bool :=
match l1, l2 with
| [], [] => true
| h1 :: t1, h2 :: t2 => if String.eqb h1 h2 then list_str_equal t1 t2 else false
| _, _ => false
end.

Fixpoint list_str_forall (l : list string) (pred : string -> bool) : bool :=
match l with
| [] => true
| h :: t => if pred h then list_str_forall t pred else false
end.

Lemma rev_app_singleton : forall {A : Type} {s : A} {l : list A}, rev l ++ [s] = rev (s :: l).
Proof. induction l.
- simpl. reflexivity.
- simpl. reflexivity.
Qed.

Lemma suffix_aux_refl : forall l, suffix_aux l l = true.
Proof.
induction l.
- simpl. reflexivity.
- simpl. rewrite String.eqb_refl. apply IHl.
Qed.

Lemma suffix_refl : forall l, suffix l l = true.
Proof.
intros l.
unfold suffix. destruct l.
- reflexivity.
- rewrite suffix_aux_refl. reflexivity.
Qed.

Lemma if_same : forall {A : Type} (x : bool) (y : Type), (if x then y else y) = y.
Proof. intros. destruct x; reflexivity. Qed.



(*

#1:

If attempted to be proved by induction on f it will get stuck on the conjunction case,
because the induction hypothesis can't be used to compose a true interpretation for the 
conjunction of two separate formulas satisfied by some, possibly different, valuations.

#2: 

Actually, it's pretty simple to prove, at least the first part of the conjunction, 
since the existential variables can be instantiated with v', the evaluation provided by 
the hypothesis.

forall v' f, interp v' f = true -> exists v'' v''', enumerate f vs v'' = Some v''' /\ 
                                   forall s, In s (vars_of_form f) -> v''' s = v' s.

forall v' v'' f, interp v' f = true -> forall s, In s (vars_of_form f) -> v' s = v'' s -> interp v'' s = true. 


forall v' v'' f, enumerate f vs v' = Some v'' -> exists v''', enumerate f vs empty_valuation = Some v'''.

#1: 
This is a refined version of the first lemma of this section which I believe might be proved (no pun intended)
more useful, but I'm not sure about `suffix (vars_of_form f) vs`. It still doesn't seem to contain enough information...

interp v' f = true -> exists v' vs, enumerate f vs v' = Some v /\ suffix (vars_of_form f) vs = true.

 -----------------------------------------------------------------
|Reasoning about arbitrary enumerate instances seems hard because |
|its list and valuation arguments can be anything, even instances |
|that cannot be constructed by an organic execution of            |
|`enumerate f (vars_of_form f) empty_valuation`.                  |
 -----------------------------------------------------------------


Lemma enumerate_progress : enumerate f (var:vars) v' = Some v' \/ enumerate f (var:vars) v' = enumerate f vars (override var v')
                                                               \/ enumerate f (var:vars) v' = enumerate f vars v'.

           
interp v' f -> enumerate f vs (sanitized v' f) = Some (sanitized v') => (apply Lemma : forall f vs v', 
                                                                       some_property vs -> 
                                                                       enumerate_valuation v' ->
                                                                       exists v'', 
                                                                       enumerate f (vars_of_form f) empty_valuation = Some v''
                                                                      )

Definition sanitized (v' : valuation) (f : form) : forall v' f s, In s (vars_of_form f) = false -> v' s = false.


exists v', enumerate f l empty_valuation = enumerate f [] v' /\ sanitized v' f.

forall v' f, enumerate f [] v' = Some v' -> exists v'', enumerate f (vars_of_form f) v'' = Some v''.

forall v' f, enumerate f (vars_of_form f) empty_evaluation = enumerate f l v' -> suffix (vars_of_form f) l /\ sanitized v' f.

#1


forall f nxt prv v' v'', enumerate f nxt (p:prv) v' = enumerate f (p:nxt) prv v' \/
                         enumerate f nxt (p:prv) v' = enumerate f (p:nxt) prv (override p v'') \/
                         enumerate f (p:nxt) prv v'' = Some v''.

Lemma organic_enumeration_reach : 
forall f nxt prv v' nxt' prv' v'', previous_enumeration nxt prv v' nxt' prv' v'' = true ->
                                   enumerate f nxt prv v' = enumerate nxt' prv' v'' \/
                                   exists v''', enumerate f nxt prv v' = Some v'''.

Base Case: free from `previous_enumeration`.
Inductive Step: 
Goal: previous_enumeration (n:nxt) prv v' nxt' prv' v'' = true ->
      enumerate f (n:nxt) prv v' = enumerate nxt' prv' v'' \/
      exists v''', enumerate f (n:nxt) prv v' = Some v'''.

IHl : previous_enumeration nxt prv v' nxt' prv' v'' = true ->
      enumerate nxt prv v' = enumerate nxt' prv' v'' \/
      exists v''', enumerate f (n:nxt) prv v' = Some v'''.

- destruct (interp v' f).
 -- [interp v' f = true] : right. exists v'. simpl. reflexivity.
 -- [interp v' f = false]: assert (H1: enumerate f nxt (n:prv) v' = enumerate f nxt prv' v'' \/ 
                                       enumerate f nxt (n:prv) v' = Some v'
                                   ) {specialize... }
                           assert (H2: enumerate f nxt (n:prv) (override n v') = enumerate f nxt prv' v'' \/ 
                                       enumerate f nxt (n:prv) (override n v') = Some v'
                                   ) {specialize... }
                           destruct H1; destruct H2.

1:

previous_enumeration (nxt prv : list string) (v' : valuation) (nxt' prv' : list string) (v'' : valuation) : bool :=
match nxt with 
| [] => false
| _  => prefix prv' prv && suffix nxt nxt' && lists_equal (rev prv ++ nxt) (rev prv' ++ nxt') && 
        previous_valuation v' v'' _ _
end.


forall v' f l, suffix (vars_of_form f) l -> sanitized v' f -> enumerate f (vars_of_form f) empty_valuation = enumerate f l v' \/
                                                              exists v'', enumerate f (vars_of_form f) empty_valuation = Some v''.


Lemma true_interp_to_some_enum:

forall v' f, interp v' f = true -> exists v'', enumerate f [] (vars_of_form f) v'' = Some v'' /\ sanitized v''.

*)


Definition sanitized (v' : valuation) (f : form) : Prop := forall v' f s, ~ In s (vars_of_form f) -> v' s = false.

Fixpoint enumerate' (f : form) (nxt prv : list string) (valn : valuation) : option valuation :=
match interp valn f with
| true  => Some valn
| false => match nxt with 
           | []         => None
           | (n'::nxt') => ordered_opts (enumerate' f nxt' (n'::prv) valn)
                                        (enumerate' f nxt' (n'::prv) (override n' valn))
           end
end.

(*
  guarantee v'' suffix of v' and element uniqueness in v' v''
  enumeration_distance := nxt' - nxt''
  previous_valuation (v' v'' : list string) (enum_dist : list string)
  match enum_dist with
   | [] => v'' = v'
   | h :: t => previous_valuation (override h v') v'' t \/ previous_valuation v' v'' t
  end.

*)
Fixpoint previous_valuation (v' v'' : valuation) (nxt' : list string)  : Prop :=
match nxt' with 
| [] => v'' = v'
| h :: t => previous_valuation (override h v') v'' t \/ previous_valuation v' v'' t
end. 

Fixpoint list_str_all_unique_aux (l : list string): bool :=
match l with 
| [] => true
| n' :: nxt' => list_str_forall nxt' (fun x => negb (String.eqb n' x)) && list_str_all_unique_aux nxt'
end.

Lemma list_str_forall_app_distr : forall l' l'' pred, list_str_forall (l' ++ l'') pred = list_str_forall l' pred && list_str_forall l'' pred.
Proof.
induction l'; intros l'' pred. 
- simpl. reflexivity.
- simpl. destruct (pred a) eqn:eq.
 -- apply IHl'.
 -- simpl. reflexivity.
Qed.

Lemma list_str_forall_app_commut : forall l' l'' pred, list_str_forall (l' ++ l'') pred = 
                                                       list_str_forall (l'' ++ l') pred.
Proof.
induction l'; intros l'' p.
- simpl. rewrite app_nil_r. reflexivity.
- assert (H: l'' ++ a :: l' = (l'' ++ [a]) ++ l'). { rewrite <- app_assoc. simpl. reflexivity. } 
  repeat rewrite H. rewrite list_str_forall_app_distr. specialize (IHl' (l'' ++ [a]) p). 
         rewrite <- IHl'. repeat rewrite list_str_forall_app_distr. simpl.
         destruct (p a).
  -- rewrite andb_true_r. reflexivity.
  -- simpl. repeat rewrite andb_false_r. reflexivity.
Qed.
   
Lemma list_str_forall_true_distr : forall l' l'' pred, list_str_forall (l' ++ l'') pred = true ->
                                                       list_str_forall l' pred = true /\ list_str_forall l'' pred = true.
Proof.
intros l' l'' pred H. induction l'.
- simpl in H. simpl. split; try reflexivity; assumption.
- unfold list_str_forall in H. simpl in H. destruct (pred a) eqn:eq1.
 -- fold list_str_forall in H. apply IHl' in H. destruct H as [H1 H2]. split.
  --- simpl. rewrite eq1. assumption.
  --- assumption.
 -- discriminate.
Qed.

Lemma list_str_all_unique_aux_app : forall l' l'', list_str_all_unique_aux (l' ++ l'') = true -> list_str_all_unique_aux l' = true /\ list_str_all_unique_aux l'' = true.
Proof.
induction l'; intros l'' H.
- simpl in H. split; simpl; try reflexivity; try assumption.
- unfold list_str_all_unique_aux in H. simpl in H. destruct (list_str_forall (l' ++ l'') (fun x : string => negb (a =? x))) eqn:eq. 
  -- apply list_str_forall_true_distr in eq. destruct eq as [eq1 eq2].
     simpl. rewrite eq1. simpl. fold list_str_all_unique_aux in H. simpl in H. apply IHl' in H. assumption.
  -- discriminate.
Qed.
 
Definition list_str_all_unique (l : list string) : Prop := 
list_str_all_unique_aux l = true.

Lemma list_str_all_unique_app : forall l' l'', list_str_all_unique (l' ++ l'') -> list_str_all_unique l' /\ list_str_all_unique l''.
Proof.
intros l' l'' H.
unfold list_str_all_unique in H. apply list_str_all_unique_aux_app in H. assumption.
Qed.


Lemma list_str_all_unique_app_same_heads : forall s l' l'', ~ list_str_all_unique (s :: l' ++ s :: l'').
Proof.
induction l'; intros l''.
- intros H. simpl in H. unfold list_str_all_unique in H. simpl in H.
  rewrite String.eqb_refl in H. simpl in H. discriminate.
- intros H. unfold list_str_all_unique in H. simpl in H. destruct (s =? a).
 -- simpl in H. discriminate.
 -- simpl in H. specialize (IHl' l''). unfold list_str_all_unique in IHl'. simpl in IHl'. destruct IHl'. 
    destruct (list_str_forall (l' ++ s :: l'') (fun x : string => negb (a =? x))).
    --- simpl in H. assumption.
    --- simpl in H. rewrite andb_false_r in H. discriminate.
Qed.

Lemma list_str_non_empty_app_all_unique : forall l' h' t' l'' h'' t'', 
                                          list_str_all_unique (l'  ++ (h'  :: t'))  ->
                                          list_str_all_unique (l'' ++ (h'' :: t'')) ->
                                          h' = h'' ->
                                          l' ++ (h' :: t') = l'' ++ (h'' :: t'' ) ->
                                          l' = l'' /\ (h' :: t') = (h'' :: t'').
Proof.
induction l'; intros h' t' l'' h'' t'' H' H'' eq H.
- simpl in H'. subst. simpl in H.
  destruct l''. 
  -- simpl in H. injection H as H. subst. split; reflexivity.
  -- simpl in H. injection H as H. subst. unfold list_str_all_unique in H'.
     apply list_str_all_unique_app_same_heads in H'. contradiction.
-  simpl in H.  destruct l'' as [|a' l''].
 -- simpl in H. injection H as H. subst. apply list_str_all_unique_app_same_heads in H'. contradiction.
 -- simpl in H. simpl in H'. simpl in H''. injection H as H. specialize (IHl' h' t' l'' h'' t'').
    assert (R1 : a :: l' ++ h' :: t' = [a] ++ l' ++ h' :: t') by reflexivity. 
    assert (R2 : a' :: l'' ++ h'' :: t'' = [a'] ++ l'' ++ h'' :: t'') by reflexivity.
    rewrite R1 in H'. apply list_str_all_unique_app in H'. destruct H' as [H1' H2'].
    rewrite R2 in H''. apply list_str_all_unique_app in H''. destruct H'' as [H1'' H2''].
    specialize (IHl' H2' H2'' eq H0). destruct IHl' as [C1 C2]. injection C2 as C2. subst.
    split; reflexivity.
Qed.
    

Definition enumeration_instance (nxt' prv' : list string) (v' : valuation) : Prop := 
list_str_all_unique (rev prv' ++ nxt').

(*
all_unique (h' :: t') -> all_unique l' -> all_unique (h'' :: t'') -> all_unique l'' -> 
h' :: t' ++ l' = h'' :: t'  ++ l'' -> h' = h'' -> t' = t''


*)

Fixpoint list_diff (l' l'' : list string) : list string :=
match l', l'' with
| h1 :: t1, h2 :: t2 => if String.eqb h1 h2 then [] else h1 :: list_diff t1 l''
| l', [] => l'
| _, _ => []
end.

Definition previous_enumeration (nxt' prv' : list string) (v' : valuation) (nxt'' prv'' : list string) (v'' : valuation) : Prop :=
suffix prv'' prv' = true /\  suffix nxt' nxt'' = true /\ (rev prv') ++ nxt' = (rev prv'') ++ nxt'' /\ list_str_all_unique ((rev prv') ++ nxt') /\ list_str_all_unique ((rev prv'') ++ nxt'') /\ previous_valuation v' v'' (list_diff nxt' nxt'').

Definition enumeration_distance {nxt' prv' nxt'' prv'' : list string} {v' v'' : valuation} (rel : previous_enumeration nxt' prv' v' nxt'' prv'' v'') : list string :=
let Hsuffix := proj1 (proj2 rel) in
let fix enumeration_distance_aux (nxt' nxt'' : list string) : list string := 
         match nxt', nxt'' with 
         | nxt', [] => nxt'
         | h1 :: t1 , h2 :: t2 => if String.eqb h1 h2 then [] else h1 :: (enumeration_distance_aux t1 nxt'')
         | [], _ :: _ => [] (* Meh but I guess it works*)
         end
in enumeration_distance_aux nxt' nxt''.



Lemma enum_dist_zero : forall nxt' prv' v' nxt'' prv'' v'' {enum : (previous_enumeration nxt' prv' v' nxt'' prv'' v'')}, 
                                                            list_diff nxt' nxt''  = [] -> 
                                                            nxt' = nxt'' /\ prv' = prv'' /\ v' = v''.
Proof.
induction nxt' as [|n' nxt']; intros prv' v' nxt'' prv'' v'' enum H.
- unfold previous_enumeration in enum.
  destruct enum as [H1 enum]. destruct enum as [H2 enum]. destruct enum as [H3 enum]. destruct enum as [H4 enum]. destruct enum as [H5 H6].
  destruct nxt''.
  -- pose H3 as H3'. repeat rewrite app_nil_r in H3'. apply rev_inj in H3'. simpl in H6. subst.
     split. reflexivity. split. reflexivity. reflexivity.
  -- discriminate.
- unfold previous_enumeration in enum.
  destruct enum as [H1 enum]. destruct enum as [H2 enum]. destruct enum as [H3 enum]. destruct enum as [H4 enum]. destruct enum as [H5 H6].
  destruct nxt'' as [|n'' nxt''].
  -- simpl in H2. discriminate.
  -- destruct (n' =? n'') as [] eqn:eq1. 
    --- apply String.eqb_eq in eq1. simpl in H6. subst. rewrite String.eqb_refl in H6. simpl in H6. subst.  
        assert (H' : rev prv' = rev prv'' /\ n'' :: nxt' = n'' :: nxt''). {
        eapply list_str_non_empty_app_all_unique; try assumption; try reflexivity. }
        destruct H' as [H1' H2']. apply rev_inj in H1'. injection H2' as H2'. subst.
        split. reflexivity. split. reflexivity. reflexivity. 
    --- simpl in H2. rewrite eq1 in H2. simpl in H. rewrite eq1 in H. discriminate.
Qed.

(* #1 *)

Lemma rev_lemma : forall l (h : string), rev l ++ [h] = rev (h :: l).
Proof.
induction l; intros h.
- simpl. reflexivity.
- simpl. reflexivity.
Qed.

Lemma suffix_pattern : forall l' l'',  suffix (l'' ++ l') l' = true.
Proof.
intros l' l''. generalize dependent l'. induction l''. intros l'.
- simpl. apply suffix_refl.
- simpl. destruct l'.
  -- reflexivity.
  -- destruct (a =? s).
     --- destruct (suffix_aux (l'' ++ s :: l') l').
         + reflexivity.
         + apply IHl''.
      --- apply IHl''.
Qed.
 

Lemma suffix_nil : forall l', suffix l' [] = true.
Proof.
induction l'; reflexivity.
Qed.

Lemma list_diff_nil : forall l', list_diff l' [] = l'.
Proof. induction l'; reflexivity. Qed.

Lemma suffix_heads_diff : forall h' l' h'' l'', suffix (h' :: l') (h'' :: l'') = true -> h' <> h'' -> suffix l' (h'' :: l'') = true.
Proof.
Admitted.

Lemma app_and_suffix : forall l1' l2' l1'' l2'', l1' ++ l2' = l1'' ++ l2'' -> suffix l2' l2'' = true -> suffix l1'' l1' = true.
Proof.
intros l1' l2' l1'' l2'' H' H''.
Admitted.

Lemma suffix_rev : forall l' l'', suffix (rev l') (rev l'') = suffix l' l''.
Proof.
Admitted.


Lemma enum_dist_gt0'': forall {n' h : string} {nxt' nxt'' prv' prv'' t : list string} {v' v'' : valuation} 
                             (enum : previous_enumeration (n'::nxt') prv' v' nxt'' prv'' v''), 
                              list_diff (n'::nxt') nxt'' = h :: t -> previous_enumeration nxt' (n'::prv') v' nxt'' prv'' v'' \/
                              previous_enumeration nxt' (n'::prv') (override n' v') nxt'' prv'' v''. 
Proof.
intros n' h nxt' nxt'' prv' prv'' t v' v'' H H'.
unfold previous_enumeration in H. destruct H as [H1 H]. destruct H as [H2 H]. destruct H as [H3 H]. destruct H as [H4 H]. destruct H as [H5 H6].
unfold previous_enumeration. destruct nxt'' as [|n'' nxt'''] eqn:eq1.
- simpl in H'. simpl in H6. injection H' as H'. subst. destruct H6.
  -- right. split.
     --- rewrite app_nil_r in H3. symmetry in H3. apply rev_eq_app in H3. 
         rewrite rev_involutive in H3. simpl in H3. rewrite <- app_assoc in H3. subst.
         apply suffix_pattern.
     --- split. apply suffix_nil.
         split. simpl. rewrite <- app_assoc. assumption.
         split. simpl. rewrite <- app_assoc. simpl. assumption.
         split. assumption. rewrite list_diff_nil. assumption.
  -- left. split.
     --- rewrite app_nil_r in H3. symmetry in H3. apply rev_eq_app in H3. 
         rewrite rev_involutive in H3. simpl in H3. rewrite <- app_assoc in H3. subst.
         apply suffix_pattern.
     --- split. apply suffix_nil.
         split. simpl. rewrite <- app_assoc. assumption.
         split. simpl. rewrite <- app_assoc. simpl. assumption.
         split. assumption. rewrite list_diff_nil. assumption.
- simpl list_diff in H'. destruct (n' =? n'') eqn:eq2.
  -- discriminate.
  -- injection H' as H'. simpl in H6. rewrite eq2 in H6. subst.
     simpl in H6. destruct H6.
     --- right. split.  apply String.eqb_neq in eq2. specialize (suffix_heads_diff h nxt' n'' nxt''' H2 eq2) as H'. 
                        assert (eq3: rev prv' ++ h :: nxt' = (rev prv' ++ [h]) ++ nxt'). { rewrite <- app_assoc. simpl. reflexivity. } rewrite eq3 in H3.
                        specialize (app_and_suffix (rev prv' ++ [h]) nxt' (rev prv'') (n'' :: nxt''') H3 H') as H''. 
                        assert (eq4: rev prv' ++ [h] = rev (h :: prv')) by reflexivity. rewrite eq4 in H''. rewrite suffix_rev in H''. 
                        apply H''.
         split. eapply suffix_heads_diff. apply H2. apply String.eqb_neq in eq2. apply eq2.
         split. simpl. rewrite <- app_assoc. simpl. assumption.
         split. simpl. rewrite <- app_assoc. simpl. assumption.
         split. simpl. assumption.
         assumption.
     --- left. split.  apply String.eqb_neq in eq2. specialize (suffix_heads_diff h nxt' n'' nxt''' H2 eq2) as H'. 
                        assert (eq3: rev prv' ++ h :: nxt' = (rev prv' ++ [h]) ++ nxt'). { rewrite <- app_assoc. simpl. reflexivity. } rewrite eq3 in H3.
                        specialize (app_and_suffix (rev prv' ++ [h]) nxt' (rev prv'') (n'' :: nxt''') H3 H') as H''. 
                        assert (eq4: rev prv' ++ [h] = rev (h :: prv')) by reflexivity. rewrite eq4 in H''. rewrite suffix_rev in H''. 
                        apply H''.
         split. eapply suffix_heads_diff. apply H2. apply String.eqb_neq in eq2. apply eq2.
         split. simpl. rewrite <- app_assoc. simpl. assumption.
         split. simpl. rewrite <- app_assoc. simpl. assumption.
         split. simpl. assumption.
         assumption.
Qed.      
         




Lemma enum_dist_gt0' : forall {n' h : string} {nxt' nxt'' prv' prv'' t : list string} {v' v'' : valuation} 
                             (enum : previous_enumeration (n'::nxt') prv' v' nxt'' prv'' v''), 
                              list_diff (n'::nxt') nxt'' = h :: t -> previous_enumeration nxt' (n'::prv') v' nxt'' prv'' v'' \/
                              previous_enumeration nxt' (n'::prv') (override n' v') nxt'' prv'' v''. 
Proof.
intros n' h nxt' nxt'' prv' prv'' t.
generalize dependent n'. generalize dependent h. generalize dependent nxt'. generalize dependent nxt''. generalize dependent prv'. generalize dependent prv''.
induction t; intros prv'' prv' nxt'' nxt' h n' v' v'' H H'.
- destruct nxt' as [|n1' nxt1'] eqn:eq1; destruct nxt'' as [|n1'' nxt1''] eqn:eq2.
  -- simpl in H'. injection H' as H'. 
     unfold previous_enumeration in H. destruct H as [H1 H]. destruct H as [H2 H]. destruct H as [H3 H]. destruct H as [H4 H]. destruct H as [H5 H6].
     rewrite app_nil_r in H3. rewrite app_nil_r in H5. simpl in H6. rewrite rev_lemma in H3. apply rev_inj in H3. 
     subst. destruct H6.
     --- right. unfold previous_enumeration. repeat rewrite app_nil_r. 
         split. apply suffix_refl.
         split. simpl. reflexivity.
         split. reflexivity.
         split. assumption.
         split. assumption.
         simpl. assumption.
     --- left. unfold previous_enumeration. repeat rewrite app_nil_r. 
         split. apply suffix_refl.
         split. simpl. reflexivity.
         split. reflexivity.
         split. assumption.
         split. assumption.
         simpl. assumption.
  -- simpl in H'. destruct (n' =? n1'') eqn:eq3.
     --- discriminate.
     --- injection H' as H'. unfold previous_enumeration in H.
         destruct H as [H1 H]. destruct H as [H2 H]. destruct H as [H3 H]. destruct H as [H4 H]. destruct H as [H5 H6].
         simpl in H2. rewrite eq3 in H2. discriminate.
  -- simpl in H'. discriminate.
  -- simpl in H'. destruct (n' =? n1'') eqn:eq3.
     --- discriminate.
     --- destruct (n1' =? n1'') eqn:eq4.
         + injection H' as H'.  symmetry in H'. unfold previous_enumeration in H.  
           destruct H as [H1 H]. destruct H as [H2 H]. destruct H as [H3 H]. destruct H as [H4 H]. destruct H as [H5 H6].
           simpl in H6. rewrite eq3 in H6. rewrite eq4 in H6. simpl in H6. subst. apply String.eqb_eq in eq4.
           assert (A' : rev prv' ++ n' :: n1' :: nxt1' = (rev prv' ++ [n']) ++ (n1' :: nxt1')). {rewrite <- app_assoc. simpl. reflexivity. }
           rewrite A' in H3. rewrite A' in H4. 
           specialize ( list_str_non_empty_app_all_unique (rev prv' ++ [n']) n1' nxt1' (rev prv'') n1'' nxt1'' H4 H5 eq4 H3) as HolyGrail.
           destruct HolyGrail as [HG1 HG2]. unfold previous_enumeration. rewrite rev_lemma in HG1. apply rev_inj in HG1. injection HG2 as HG2. subst.
           destruct H6.
           ++ right. 
              split. apply suffix_refl.
              split. apply suffix_refl.
              split. reflexivity.
              split. assumption.
              split. assumption.
              simpl. rewrite String.eqb_refl. simpl. assumption.
           ++ left. 
              split. apply suffix_refl.
              split. apply suffix_refl.
              split. reflexivity.
              split. assumption.
              split. assumption.
              simpl. rewrite String.eqb_refl. simpl. assumption.
         + discriminate.
- unfold previous_enumeration in H. destruct H as [H1 H]. destruct H as [H2 H]. destruct H as [H3 H]. destruct H as [H4 H]. destruct H as [H5 H6].
  simpl in H'. destruct nxt'' as [| n'' nxt'''] eqn:eq1.
  -- simpl in H6. unfold previous_enumeration. destruct H6.
     --- right. split.
         + (* H3 *) admit.
         + split. apply suffix_nil_true.
           split. simpl. rewrite <- app_assoc. assumption.
           split. simpl. rewrite <- app_assoc. assumption.
           split. simpl. assumption.
           simpl. rewrite list_diff_nil. assumption.
     --- left. split.
         + (* H3 *) admit.
         + split. apply suffix_nil_true.
           split. simpl. rewrite <- app_assoc. assumption.
           split. simpl. rewrite <- app_assoc. assumption.
           split. simpl. assumption.
           simpl. rewrite list_diff_nil. assumption.
   -- destruct (n' =? n'') eqn:eq2.
      --- discriminate.
      --- injection H' as H'. unfold previous_enumeration. simpl in H6. rewrite eq2 in H6. simpl in H6. destruct H6.
          + right. split.
            ++ admit. (* H3 *)
            ++ split. admit. (* H2 *)
               split. simpl. rewrite <- app_assoc. simpl. 
               assumption. 
               split. simpl. rewrite <- app_assoc. simpl. assumption.
               split. assumption. assumption.
          + left. split.
            ++ admit. (* H3 *)
            ++ split. admit. (* H2 *)
               split. simpl. rewrite <- app_assoc. simpl. 
               assumption. 
               split. simpl. rewrite <- app_assoc. simpl. assumption.
               split. assumption. assumption.
Admitted.

  (* destruct nxt'' as [| n1'' [|n2'' nxt2'']] eqn:eq1.
  -- simpl in H'. injection H' as H'. destruct t as [|n2' nxt2'] eqn:eq2.
     --- subst. simpl in H6. unfold previous_enumeration. simpl. destruct H6.
         + right.
           split.
           ++ admit. (*rev prv' ++ [h; a] = rev prv'' ++ []*)
           ++ split. reflexivity.
              split. rewrite <- app_assoc. simpl. assumption.
              split. rewrite <- app_assoc. simpl. assumption.
              split. assumption.
              assumption.
         + left.
           split.
           ++ admit. (*rev prv' ++ [h; a] = rev prv'' ++ []*)
           ++ split. reflexivity.
              split. rewrite <- app_assoc. simpl. assumption.
              split. rewrite <- app_assoc. simpl. assumption.
              split. assumption.
              assumption.
      --- subst. simpl in H6. unfold previous_enumeration. destruct H6.
          + right.
            split.
            ++ admit.  (* H3 : rev prv' ++ h :: a :: n2' :: nxt2' = rev prv'' ++ [] *)
            ++ split. reflexivity.
               split. simpl. rewrite <- app_assoc. assumption.
               split. simpl. rewrite <- app_assoc. assumption.
               split. assumption. 
               simpl. assumption.
          + left.
            split.
            ++ admit.  (* H3 : rev prv' ++ h :: a :: n2' :: nxt2' = rev prv'' ++ [] *)
            ++ split. reflexivity.
               split. simpl. rewrite <- app_assoc. assumption.
               split. simpl. rewrite <- app_assoc. assumption.
               split. assumption. 
               simpl. assumption.
   -- *)
           
(* Lemma list_str_non_empty_app_all_unique : forall l' h' t' l'' h'' t'', 
                                          list_str_all_unique (l'  ++ (h'  :: t'))  ->
                                          list_str_all_unique (l'' ++ (h'' :: t'')) ->
                                          h' = h'' ->
                                          l' ++ (h' :: t') = l'' ++ (h'' :: t'' ) ->
                                          l' = l'' /\ (h' :: t') = (h'' :: t''). *)




Lemma enum_dist_gt0 : forall {n' h : string} {nxt' nxt'' prv' prv'' t : list string} {v' v'' : valuation} 
                             (enum : previous_enumeration (n'::nxt') prv' v' nxt'' prv'' v''), 
                     list_diff (n'::nxt') nxt'' = h :: t -> previous_enumeration nxt' (n'::prv') v' nxt'' prv'' v'' \/
                                                            previous_enumeration nxt' (n'::prv') (override n' v') nxt'' prv'' v''. 
Proof.
intros n' h nxt'.
generalize dependent n'. generalize dependent h. 
induction nxt'; intros h n' nxt'' prv' prv'' t v' v'' H H'.
- unfold previous_enumeration in H.
  destruct H as [H1 H]. destruct H as [H2 H]. destruct H as [H3 H]. destruct H as [H4 H]. destruct H as [H5 H6].
  (* Second case should be a contradiction by H'*)
  destruct nxt'' as [|n'' [|n''' nxt''']].
  -- simpl in H'. injection H' as H'. subst. simpl in H6. rewrite app_nil_r in H3. rewrite app_nil_r in H5.
     destruct H6.
     --- right. unfold previous_enumeration. repeat rewrite app_nil_r. simpl. rewrite rev_lemma in H3. apply rev_inj in H3. subst.
         split. apply suffix_refl. split. reflexivity. split. rewrite rev_lemma. reflexivity. split. assumption.
         split. assumption. reflexivity.
     --- left. unfold previous_enumeration. repeat rewrite app_nil_r. simpl.  rewrite rev_lemma in H3. apply rev_inj in H3. subst.
         split. apply suffix_refl. split. reflexivity. split. rewrite rev_lemma. reflexivity. split. assumption.
         split. assumption. reflexivity.
  -- simpl in H2. destruct (n' =? n'') eqn:eq. 
     --- apply String.eqb_eq in eq. subst. simpl in H'. rewrite String.eqb_refl in H'. discriminate.
     --- discriminate.
  -- simpl in H2. destruct (n' =? n'').
     --- discriminate.
     --- discriminate.
 - unfold previous_enumeration in H. destruct H as [H1 H]. destruct H as [H2 H]. destruct H as [H3 H]. destruct H as [H4 H]. destruct H as [H5 H6].
   




Lemma organic_enumeration_reach : forall f nxt' prv' v' nxt'' prv'' v'',
                                  previous_enumeration nxt' prv' v' nxt'' prv'' v'' ->
                                  enumerate' f nxt' prv' v' = enumerate' f nxt'' prv'' v'' \/
                                  exists v''', enumerate' f nxt' prv' v' = Some v'''.
Proof.
induction nxt' as [| n' nxt']; intros prv' v' nxt'' prv'' v'' H.
- unfold previous_enumeration in H. 
  destruct H as [H1 H]. destruct H as [H2 H]. destruct H as [H3 H4].
  destruct nxt''.
   -- simpl in H3. repeat rewrite app_nil_r in H3. apply rev_inj in H3.
      unfold previous_valuation in H4. subst. left. reflexivity.
   -- unfold suffix in H2. discriminate.      
- simpl. destruct (interp v' f) eqn:eq69.
 -- right. eexists. reflexivity.
 -- assert (H': previous_enumeration (n' :: nxt') prv' v' nxt'' prv'' v''). { assumption. } unfold previous_enumeration in H. destruct H as [H1 H]. destruct H as [H2 H]. destruct H as [H3 H4].
    destruct nxt' as [] eqn:eq1; destruct nxt'' as [] eqn:eq2.
    --- unfold previous_valuation in H4. destruct H4.
     + destruct (enumerate' f [] (n'::prv') v').
      ++ simpl. right. eexists. reflexivity.
      ++ simpl. left. subst. reflexivity.
     + subst. unfold ordered_opts. unfold enumerate'. destruct (interp v' f).
      ++ left. reflexivity.
      ++ destruct (interp (override n' v') f).
       +++ right. eexists. reflexivity.
       +++ left. reflexivity.
    --- unfold previous_valuation in H4. destruct H4.
     + destruct (enumerate' f [] (n' :: prv') v') as [] eqn:eq3. 
      ++ simpl. right. eexists. reflexivity.
      ++ simpl. left. subst.  destruct l.
       +++ pose H2 as H2'. destruct (n' =? s) as [] eqn:eq4 in H2'. simpl in H2'. rewrite eq4 in H2'. 
        * apply String.eqb_eq in eq4. rewrite <- eq4. destruct (interp (override n' v')) as [] eqn:eq5.
         ** reflexivity.
         ** simpl. rewrite eq5. simpl. admit.
        * simpl in H2'. rewrite eq4 in H2'. discriminate.
       +++ unfold suffix in H2. simpl in H2. destruct (n' =? s); discriminate.
     + unfold enumerate'. destruct (interp v' f) as [] eqn:eq3. 
      ++ simpl. right. eexists. reflexivity.
      ++ simpl. subst. destruct l.
       +++ simpl in H2. destruct (n' =? s) eqn:eq4.  
        * apply String.eqb_eq in eq4. rewrite <- eq4. destruct (interp (override n' v')) as [] eqn:eq5.
         ** right. eexists. reflexivity.
         ** rewrite eq3. simpl. left. reflexivity.
        * discriminate.
       +++ simpl in H2. replace (if n' =? s then false else false) with false in H2. discriminate. destruct (n' =? s); reflexivity.
    --- destruct (enumeration_distance H') eqn:eq3.
     + unfold enumeration_distance in eq3. discriminate.
     + pose proof (
            @enum_dist_gt0 n' s0 (s :: l) [] prv' prv'' l0 v' v'' H' eq3
       ) as Hresult. destruct Hresult.
       ++ apply IHnxt' in H. destruct (enumerate' f (s::l) (n'::prv') v'); destruct (enumerate' f (s::l) (n'::prv') (override n' v')) eqn:eq4.
        +++ simpl. right. eexists. reflexivity.
        +++ simpl. right. eexists. reflexivity.
        +++ simpl. right. eexists. reflexivity.
        +++ simpl. left. destruct H.
         * unfold enumerate' in H. destruct (interp v'' f) eqn:eq5.
          ** discriminate.
          ** reflexivity.
         * destruct H. discriminate.
      ++ apply IHnxt' in H. destruct (enumerate' f (s::l) (n'::prv') v'); destruct (enumerate' f (s::l) (n'::prv') (override n' v')) eqn:eq4.
        +++ simpl. right. eexists. reflexivity.
        +++ simpl. right. eexists. reflexivity.
        +++ simpl. right. eexists. reflexivity.
        +++ simpl. left. destruct H.
         * unfold enumerate' in H. destruct (interp v'' f) eqn:eq5.
          ** discriminate.
          ** reflexivity.
         * destruct H. discriminate.
    --- destruct (enumeration_distance H') eqn:eq3.
     + apply enum_dist_zero in eq3. destruct eq3 as [H1' eq3]. destruct eq3 as [H2' H3']. 
       injection H1' as []. subst. left. simpl. rewrite eq69. reflexivity.
     + pose proof ( @enum_dist_gt0 n' s1 (s :: l) (s0 :: l0) prv' prv'' l1 v' v'' H' eq3
                  ) as Hdist. destruct Hdist.
       ++ apply IHnxt' in H. destruct (enumerate' f (s::l) (n'::prv') v') eqn:eq5; destruct (enumerate' f (s::l) (n'::prv') (override n' v')) eqn:eq4.
        +++ simpl. right. eexists. reflexivity.
        +++ simpl. right. eexists. reflexivity.
        +++ simpl. right. eexists. reflexivity.
        +++ simpl. left. destruct H.
         * unfold enumerate' in H. destruct (interp v'' f) eqn:eq6.
          ** discriminate.
          ** assumption.
         * destruct H. discriminate.   
       ++ apply IHnxt' in H. destruct (enumerate' f (s::l) (n'::prv') v'); destruct (enumerate' f (s::l) (n'::prv') (override n' v')) eqn:eq4.
        +++ simpl. right. eexists. reflexivity.
        +++ simpl. right. eexists. reflexivity.
        +++ simpl. right. eexists. reflexivity.
        +++ simpl. left. destruct H.
         * unfold enumerate' in H. destruct (interp v'' f) eqn:eq5.
          ** discriminate.
          ** assumption.
         * destruct H. discriminate.
Admitted.

Lemma true_interp_to_some_enum : forall f v', interp v' f = true -> exists v', enumerate' f [] (vars_of_form f) v' = Some v'.
Proof.
Admitted.

Lemma enumerate'_complete : forall f, satisfiable f -> exists v'', enumerate' f (vars_of_form f) [] empty_valuation = Some v''.
Proof.
intros f H. unfold satisfiable in H. destruct H as [v' H].
apply true_interp_to_some_enum in H. destruct H as [v'' H].
specialize (organic_enumeration_reach f (vars_of_form f) [] empty_valuation [] (vars_of_form f) v'') as H'.
rewrite H in H'. destruct H'.
- admit.
- exists v''. apply H0.
- apply H0.
Admitted.


Lemma true_interp_implies_enumerate : forall v' f, interp v' f = true -> exists v'' v''' vs, enumerate f vs v'' = Some v''' /\
                                                                         forall s, In s (vars_of_form f) -> v''' s = v' s.
Proof.
Admitted.


Lemma sanitize_valuation : forall v' v'' f, interp v' f = true -> forall s, In s (vars_of_form f) -> v' s = v'' s -> interp v'' f = true.
Proof.
Admitted.

Lemma enumerate_reaches_valuation : forall v' v'' f vs, enumerate f vs v' = Some v'' -> exists v''', enumerate f (vars_of_form f) empty_valuation = Some v'''.
Proof.
Admitted.

Lemma enumerate_complete : forall f, satisfiable f -> exists v', enumerate f (vars_of_form f) empty_valuation = Some v'.
Proof.
intros f H.  
      
 

Lemma no_var_impl_empty_valn : forall f v', interp v' f = true -> (vars_of_form f) = [] -> enumerate f (vars_of_form f) empty_valuation = Some empty_valuation.
Proof.
intros f v' H1 H2.
rewrite H2. simpl. unfold interp in H1. Admitted.
 
(* Lemma interp_true_impl_exists_valn : forall f v' interp v' f = true -> exists v'', find_valuation f = Some v'' 
   Given `interp_true_impl_exists_valn`
*)

Lemma interp_true_impl_exists_valn : forall f v', interp v' f = true -> exists v'', find_valuation f = Some v''.
Proof.
Admitted.



Lemma solver_opt_equivalent : forall f, solver (optimise f) = true <-> satisfiable f.
Proof.  
intro f.
split.
- unfold solver. unfold satisfiable. destruct (find_valuation (optimise f)) as [] eqn:eq1.
 -- intros _. apply find_valuation_sound in eq1. eexists. rewrite optimise_sound in eq1. apply eq1.
 -- intros. discriminate.
- intro H. unfold satisfiable in H. destruct H as [v' H]. unfold solver. 
  rewrite <- optimise_sound in H. apply interp_true_impl_exists_valn in H. destruct H as [v'' H]. rewrite H. reflexivity.
Qed.
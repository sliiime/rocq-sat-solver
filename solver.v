(* Author: Konstantinos Seiras 827915*)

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

(* Define notation that is going to make proofs more readable *)
Notation "'T'"   := ttrue  (at level 70).
Notation "'F'"   := ffalse (at level 70).
Notation "x 'v' y" := (disj x y) (at level 85).
Notation "x 'n' y" := (conj x y)  (at level 80).
Notation "? x"     := (var x) (at level 70).
Notation "~~ x"    := (neg x) (at level 75).
Notation "x --> y" := (impl x y) (at level 100). 

(* Define a sequence operator to avoid nesting function calls into each other and make code more readable  *)
Notation "x |> f"  := (f x) (at level 40, left associativity, only parsing).

(* Demonstrate how the previously defined notation works in practise.
   Note that the letter 'v' is used to denote disjunctions and the letter 'n'
   to denote conjunctions respectively. Even though this makes logical propositions look 
   more pretty (❀❛ ֊ ❛„)♡ it prevents us from using those letters as variables. *)
Definition true_or_false  : form :=  T v F.
Definition true_and_false : form :=  T n F.
Definition impl_example : form := true_or_false --> true_and_false.
Definition neg_example : form := ~~ impl_example.
Definition var_example : form := ?"x" --> ?"x"  v ?"y".

(* Define a function that takes two options as arguments and returns the first one if its constructor is 
  'Some' otherwise returns the second option. *)
Definition ordered_opts {A : Type} (o o' : option A) : option A :=
match o with 
| None => o'
| some => some
end.

(* A valuation is simply a function that given a string, which potentially corresponds to a variable name, 
   returns the truth value assigned to that variable. *)
Definition valuation := string -> bool.

(* Initially a valuation assigns all variables to false. *)
Definition empty_valuation : string -> bool := fun x => false.

(* Define a function that takes as arguments a variable name and a valuation and returns a new valuation that
   assigns the variable's truth value whose string name was received to true. *)
Definition override (vn : string) (valn : valuation) : valuation := fun x => if String.eqb vn x then true else valn x.

(* Define the interpretation of a formula as a function that takes as arguments a valuation and a form 
   and returns the truth value of the received form. *)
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

(* A formula is satisfiable if there exists an interpretation under which the formula's truth value is true. *)
Definition satisfiable (f : form) : Prop := 
exists valn : valuation, interp valn f = true.

(* Define an auxilary function which takes as an argument a formula and returns a list with the formula's variable names.

   To filter out duplicate names from the returned list, the function 'List.nodup' was used along with the string 
   comperator 'string_dec' which where both imported from rocq's string library. Even though this might violate 
   the project's rules, I believe that defining such low level constructs falls outside of the intended scope of the project. *)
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

(* Define recursive function 'enumerate' which takes as arguments a formula, a list of variable names that are to be 
   assigned a truth value, a list of variable names that have been assigned a truth value by a previous call to 'enumerate'
   and a valuation that is derived by assigning a truth value to the variables in 'prv'. 
   
   Given the way 'override' was defined one might think that assigning a value to a variable means making that variable
   true. However, in the context of enumerations the variables that have been assigned a truth value are those that are 
   contained in 'prv' regardless of their truth value. *)
Fixpoint enumerate (f : form) (nxt prv : list string) (valn : valuation) : option valuation :=
match interp valn f with
| true  => Some valn
| false => match nxt with 
           | []         => None
           | (n'::nxt') => ordered_opts (enumerate f nxt' (n'::prv) valn)
                                        (enumerate f nxt' (n'::prv) (override n' valn))
           end
end.

(* Define function 'find_valuation' which receives a formula and returns a valuation that satisfies that formula 
   wrapped in a 'Some' if the formula is satisfiable and none otherwise. *)
Definition find_valuation (f : form) : option valuation := 
let vars := vars_of_form f in 
enumerate f vars [] empty_valuation. 

(* Define function 'solver' which takes as an argument a formula and returns whether the solver can find a satisfying
   valuation for that formula or not. *)
Definition solver (f : form) : bool := 
match find_valuation f with 
 | Some _ => true
 | None   => false
end.

(* 
--- Exercise 2.6 ---
Satisfiable is a proposition which states that a formula is satisfiable if there exists some valuation under which it evaluates to true.
Satisfiability of a formula is a property which can be proved by a valuation without taking into account how that valuation was constructed.

The solver on the other hand is a function which returns whether a form is satisfiable following an enumeration procedure of all the 
possible valuations that can be constructed using the variables that ocur in the formula. Given that the solver has been constructed 
correctly, it can be used to prove the satisfiability of a formula.
*)

Example solvable1 : solver (? "x" --> ? "y" v ~~ ? "x") = true.
Proof. reflexivity. Qed.

Example solvable2 : solver ((? "x" v ? "y") n (~~ ? "x" v ? "y") n ( ? "x" v ~~ ? "y")) = true.
Proof. reflexivity. Qed.

Example unsolvable1 : solver ((? "x" v ? "y") n (~~ ? "x" v ? "y") n ( ? "x" v ~~ ? "y") n ( ~~ ? "x" v ~~ ? "y")) = false.
Proof. reflexivity. Qed.

Example unsolvable2 : solver ((? "x" --> ? "y") n ? "x" n ~~ ? "y") = false.
Proof. reflexivity. Qed.

(* The lemma is a more general form of the statement:
   forall f v', enumerate f (vars_of_form f) [] empty_valuation = Some v' -> interp f v' = true
   which is essential to prove that the solver is sound.  
   
   Induction is applied on the list of unassigned variables.

   Base case: No variables are left unassigned, meaning a leaf 'enumerate' node has been reached.
              By examining 'interp v' f' we infer that its value must be true otherwise a contradiction occurs
              and with that the base case is completed.
   
   Induction Step:

   Induction Hypothesis: forall f prv v' v'', enumerate f nxt prv v' = Some v'' -> interp v'' f = true.
   Assumption: enumerate f (n':nxt) prv v' = Some v''
   Goal: interp v'' f = true.

   In the induction step, 'enumerate' is an internal node of the tree of enumerations. Initially, it is checked whether 
   the valuation that corresponds to the current node satisfies the formula. If it does, the goal has been proved, 
   otherwise the child nodes have to be examined. If both of them terminate without returning an enumeration a contradiction 
   occurs from the assumption, thus at least one them must return an enumeration that satisfies f. By applying the induction 
   hypothesis to the node that returns an enumeration the goal is proved. 
*)
Lemma enumerate_sound : forall f nxt prv v' v'', enumerate f nxt prv v' = Some v'' -> interp v'' f = true.
Proof. 
intros f nxt. generalize dependent f. induction nxt; intros f prv v' v'' H.
- simpl in H. destruct (interp v' f) eqn:eq.
  -- injection H as H. subst. assumption.
  -- discriminate.
- simpl in H. destruct (interp v' f) eqn:eq1. 
  -- injection H as H. subst. assumption.
  -- destruct (enumerate f nxt (a :: prv) v') eqn:eq2.
     --- apply IHnxt in eq2. simpl in H. injection H as H. subst. assumption.
     --- simpl. destruct (enumerate f nxt (a :: prv) (override a v')) eqn:eq3.
         + simpl in H. injection H as H. apply IHnxt in eq3. subst. assumption.  
         + simpl in H. discriminate.
Qed. 

(* Auxilary lemma to prove solver soundness. 

   The lemma 'enumerate_sound' is specialized with the root enumeration to prove the goal. *)
Lemma find_valuation_sound : forall f v', find_valuation f = Some v' -> interp v' f = true.
intros.
unfold find_valuation in H. apply enumerate_sound in H. apply H.
Qed.

(* Lemma that proves that the solver is sound. 
   
   The return value of find_valuation is examined and either a contradiction is reached or 
   find_valuation_sound is applied to prove the goal. *)
Theorem solver_sound : forall f, solver f = true -> satisfiable f.
Proof.
intros f H.
unfold solver in H. destruct (find_valuation f) as [] eqn:eq1.
 - unfold find_valuation in eq1. apply enumerate_sound in eq1. unfold satisfiable. eexists. apply eq1.
 - discriminate.
Qed.

(* Define function 'optimise' which takes as an argument a formul and reduces it to a an equivalent formula 
   that does not contain redundant sub-formulas. 
   
   A slightly extended optimiser compared to the one described in the assignments specification. 
   Recursively optimises each sub-formula before optimising the formula itself. 
   
   The possible optimisations are the following:

   True or X       = True
   X or True       = True
   False or X      = X
   X or False      = X
   False or False  = False
   False and False = False 
   True and True   = True
   False and X     = False
   X and False     = False
   True and X      = X
   X and True      = X
   False -> X      = True
   True  -> X      = X
   X  -> False     = ~ X
   True  -> False  = False 
   True -> True    = True
   False -> True   = True
*)
Fixpoint optimise (f : form) : form :=
match f with
| T => T
| F => F
| ? x => ? x
| x v y => match (optimise x, optimise y) with
           | (T, _) | (_, T) => T
           | (F, F)          => F
           | (F, o) | (o, F) => o
           | (x', y') => x' v y'
           end
| x n y => match (optimise x, optimise y) with
           | (T, T) => T
           | (F, _) | (_, F) => F
           | (T, o) | (o, T) => o
           | (x', y' ) => x' n y' 
           end
| ~~ x  => match optimise x with 
           | T => F
           | F => T
           | x' => ~~ x'
           end
| x --> y => match (optimise x, optimise y) with
             | (_, T) | (F, _) => T
             | (T, F) => F
             | (T, y') => y'
             | (x', F) => ~~ x'
             | (x', y') => x' --> y'
             end
end.

From Stdlib Require Import Bool.

(* Define function 'list_str_equal' that takes as arguments two string lists and returns the result of 
   a pairwise comparison of their elements. *)
Fixpoint list_str_equal (l1 l2 : list string) : bool :=
match l1, l2 with
| [], [] => true
| h1 :: t1, h2 :: t2 => if String.eqb h1 h2 then list_str_equal t1 t2 else false
| _, _ => false
end.

(* Define function 'suffix' that takes as arguments two string lists and checks whether the latter is a 
   suffix of the former. *)
Fixpoint suffix (t q : list string) : bool :=
match q with 
| [] => true
| _ => match t with 
        | h :: t' => if list_str_equal t q then true else suffix t' q
        | [] => false
       end
end.
 

Example suffix1 : suffix ["a"; "b"; "c"] ["c"] = true.
Proof. simpl. reflexivity. Qed.

Example suffix2: suffix ["p";"i";"n";"e";"a";"p";"p";"l";"e"] ["a";"p";"p";"l";"e"] = true.
Proof. simpl. reflexivity. Qed.

Example suffix3: suffix ["q";"w";"e";"r";"t";"e";"x"] ["r";"t";"e"] = false.
Proof. simpl. reflexivity. Qed.

(* Define recursive function 'list_str_forall' that takes as arguments a string list and a predicate on a string and 
   returns whether all the elements of the list satisfy that predicate. *)
Fixpoint list_str_forall (l : list string) (pred : string -> bool) : bool :=
match l with
| [] => true
| h :: t => if pred h then list_str_forall t pred else false
end.

(* Define 'list_diff' which takes as arguments two lists and returns all the elements of l' that are not equal
   with the head of l''.

   The use of this function will become clear in the construction of the proof of the solver's completeness. 
   It is used two calculate the "difference" between the unassigned variables of two related enumeration states.
   In case the returned list is empty, it is signified that the two states are identical, otherwise e' is an 
   ancestor of e''. *)
Fixpoint list_diff (l' l'' : list string) : list string :=
match l', l'' with
| h1 :: t1, h2 :: t2 => if String.eqb h1 h2 then [] else h1 :: list_diff t1 l''
| l', [] => l'
| _, _ => []
end.

(* The function 'list_str_equal' is reflexive. *)
Lemma list_str_equal_refl : forall l, list_str_equal l l = true.
Proof.
induction l.
- simpl. reflexivity.
- simpl. rewrite String.eqb_refl. apply IHl.
Qed.

(* Truthfulness of 'list_str_equal_eq' implies propositional equality of its arguments. *)
Lemma list_str_equal_eq : forall l' l'', list_str_equal l' l'' = true -> l' = l''.
Proof.
induction l'; intros l'' H.
- destruct l''.
  -- reflexivity.
  -- discriminate.
- destruct l''.
  -- simpl in H. discriminate.
  -- simpl in H. destruct (a =? s) eqn:eq.
     --- apply String.eqb_eq in eq. apply IHl' in H. subst. reflexivity.
     --- discriminate.
Qed.

(* The function 'suffix' is reflexive. *)
Lemma suffix_refl : forall l, suffix l l = true.
Proof.
intros l.
unfold suffix. destruct l.
- reflexivity.
- rewrite list_str_equal_refl. reflexivity.
Qed.

(* Adhoc lemma used to eliminate `if` statements whose branches contain the same value. *)
Lemma if_same : forall {A : Type} (x : bool) (y : Type), (if x then y else y) = y.
Proof. intros. destruct x; reflexivity. Qed.

(* The empty list is a suffix of all lists. *)
Lemma suffix_nil : forall l', suffix l' [] = true.
Proof.
induction l'; reflexivity.
Qed.

(* The list_difference between a list and the empty list is the former list. *)
Lemma list_diff_nil : forall l', list_diff l' [] = l'.
Proof. induction l'; reflexivity. Qed.

(* A lemma which states that when the head of a list does not match the head of its suffix then the suffix must 
   also be a suffix of its tail. *)
Lemma suffix_heads_diff : forall h' l' h'' l'', suffix (h' :: l') (h'' :: l'') = true -> h' <> h'' -> suffix l' (h'' :: l'') = true.
Proof.
intros h' l'. generalize dependent h'. induction l'; intros h' h'' l'' H H'.
- simpl in H. apply String.eqb_neq in H'. rewrite H' in H. discriminate.
- apply String.eqb_neq in H'. unfold suffix in H. unfold list_str_equal in H. rewrite H' in H.  simpl. assumption.
Qed.

(* A list is equal to any of its suffixes with the missing prefix appended to it. *)
Lemma suffix_replace : forall l' l'', suffix l' l'' = true -> exists c, l' = c ++ l''.
Proof.
induction l'; intros l'' H.
- simpl in H. destruct l''.
  -- exists []. simpl. reflexivity.
  -- discriminate.
- destruct l''. 
  -- exists (a :: l'). rewrite app_nil_r. reflexivity.
  -- simpl in H. destruct (a =? s) eqn:eq1. 
     --- apply String.eqb_eq in eq1. destruct (list_str_equal l' l'') eqn:eq2.
         + apply list_str_equal_eq in eq2. subst. exists []. simpl. reflexivity. 
         + apply IHl' in H. destruct H as [c']. exists (a::c').
           simpl. subst. reflexivity.
     --- apply IHl' in H. destruct H as [c']. exists (a::c'). subst. reflexivity.
Qed.

(* Define recursive function 'related_valuations' which takes as arguments two valuations of related enumerations
   and their list difference and returns a proposition which lists the possible ways v'' could have been constructed. *)
Fixpoint related_valuations (v' v'' : valuation) (diff : list string)  : Prop :=
match diff with 
| [] => v'' = v'
| d :: diff => related_valuations (override d v') v'' diff \/ related_valuations v' v'' diff
end. 

(* Sanitized Valuations 
   A valuation is called sanitized with respect to a formula when it assigns as true only variables of the formula. 
   There are two different definitions of 'Sanitized Valuations', one functional and one propositional. *)
Fixpoint sanitize_aux (v' v'' : valuation) (vars : list string) : valuation :=
match vars with
   | [] => v'' 
   | x :: xs => if Bool.eqb (v' x) true then sanitize_aux v' (override x v'') xs else sanitize_aux v' v'' xs
end.

(* Functional definition of Sanitized Valuations *)
Definition sanitize (v' : valuation) (f : form) : valuation :=
sanitize_aux v' empty_valuation (vars_of_form f).

(* Propositional definition of Sanitized Valuations *)
Definition sanitized (v' : valuation) (f : form) : Prop := 
related_valuations empty_valuation v' (vars_of_form f).

(* Define recursive auxiliary function 'list_str_all_unique_aux' used to define 'list_str_all_unique'. *)
Fixpoint list_str_all_unique_aux (l : list string): bool :=
match l with 
| [] => true
| n' :: nxt' => list_str_forall nxt' (fun x => negb (String.eqb n' x)) && list_str_all_unique_aux nxt'
end.

(* Define lemma 'list_str_forall_app_inv' which states that when a predicate is true for all the elements of 
   the concatenation of a list, it is also true for each of the lists separately. *)
Lemma list_str_forall_app_inv : forall l' l'' pred, list_str_forall (l' ++ l'') pred = true ->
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

Lemma list_str_all_unique_aux_app_inv : forall l' l'', list_str_all_unique_aux (l' ++ l'') = true -> list_str_all_unique_aux l' = true /\ list_str_all_unique_aux l'' = true.
Proof.
induction l'; intros l'' H.
- simpl in H. split; simpl; try reflexivity; try assumption.
- unfold list_str_all_unique_aux in H. simpl in H. destruct (list_str_forall (l' ++ l'') (fun x : string => negb (a =? x))) eqn:eq. 
  -- apply list_str_forall_app_inv in eq. destruct eq as [eq1 eq2].
     simpl. rewrite eq1. simpl. fold list_str_all_unique_aux in H. simpl in H. apply IHl' in H. assumption.
  -- discriminate.
Qed.

(* Proposition which declares that all the elements of a string are unique *)
Definition list_str_all_unique (l : list string) : Prop := 
list_str_all_unique_aux l = true.

(* Propositional representation of the 'list_str_forall_app_inv' lemma *)
Lemma list_str_all_unique_app_inv : forall l' l'', list_str_all_unique (l' ++ l'') -> list_str_all_unique l' /\ list_str_all_unique l''.
Proof.
intros l' l'' H.
unfold list_str_all_unique in H. apply list_str_all_unique_aux_app_inv in H. assumption.
Qed.

(* Lemma which states that no duplicate elements can be contained in a string list of unique elements. *)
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
    rewrite R1 in H'. apply list_str_all_unique_app_inv in H'. destruct H' as [H1' H2'].
    rewrite R2 in H''. apply list_str_all_unique_app_inv in H''. destruct H'' as [H1'' H2''].
    specialize (IHl' H2' H2'' eq H0). destruct IHl' as [C1 C2]. injection C2 as C2. subst.
    split; reflexivity.
Qed.
    
(* Define proposotion 'related_enumerations' which expresses the invariant condition between two related enumerations 
   Essentially, the invariant is a conjunction of other invariant conditions that can be used to identify enumerations
   that are related to each other. Its meaning is the following:
   
   - (suffix prv'' prv'): 
     The successors of an enumeration may have assigned a truth value to a superset of the variables that have been 
     assigned by their ancestors.
   
   - (suffix nxt' nxt''):
     The ancestors of an enumeration may have not yet assigned a truth value to variables that are assigned by their 
     children.

   - (rev prv') ++ nxt' = (rev prv''):
     Concatenating the reverse list of the previously assigned variables and the variables to be assigned of two related
     notes should result to lists equal to each other.

   - list_str_all_unique ((rev prv') ++ nxt') /\ list_str_all_unique ((rev prv'') ++ nxt'')
     The concatenation of the variables that have been assigned and of the variable to be assigned result to a list with
     no duplicate elements.
   
   - related_valuations v' v'' (list_diff nxt' nxt''):
     The valuation that has been constructed to the point of creation of an enumeration node can be constructed by 
     applying the `override` function to the list difference (`list_diff`) and valuation of any of its ancestors.

   Note that the first 4 conditions are true for any two enumeration nodes that might not even be related, but the last 
   condition holds only between two related nodes. Finally, note that `related_enumerations` is reflective. *)
Definition related_enumerations (nxt' prv' : list string) (v' : valuation) (nxt'' prv'' : list string) (v'' : valuation) : Prop :=
suffix prv'' prv' = true /\  suffix nxt' nxt'' = true /\ (rev prv') ++ nxt' = (rev prv'') ++ nxt'' /\ list_str_all_unique ((rev prv') ++ nxt') /\ list_str_all_unique ((rev prv'') ++ nxt'') /\ related_valuations v' v'' (list_diff nxt' nxt'').

(* Prove that `related_enumerations` is reflective. *)
Lemma related_enumerations_refl : forall nxt' prv' v' nxt'' prv'' v'' {enum : (related_enumerations nxt' prv' v' nxt'' prv'' v'')}, 
                                                            list_diff nxt' nxt''  = [] -> 
                                                            nxt' = nxt'' /\ prv' = prv'' /\ v' = v''.
Proof.
intros nxt' prv' v' nxt'' prv'' v'' H H'.
unfold related_enumerations in H. destruct H as [H1 H]. destruct H as [H2 H]. destruct H as [H3 H]. destruct H as [H4 H]. destruct H as [H5 H6].
destruct nxt' as [|n' nxt']; destruct nxt'' as [|n'' nxt''].
- split. reflexivity.
  split. repeat rewrite app_nil_r in H3. apply rev_inj in H3. assumption.
  simpl in H6. symmetry. assumption.
- simpl in H2. discriminate.
- simpl in H'. discriminate.
- destruct (n' =? n'') eqn:eq.
  -- apply String.eqb_eq in eq. specialize (@list_str_non_empty_app_all_unique (rev prv') n' nxt' (rev prv'') n'' nxt'' H4 H5 eq H3) as H''.
     destruct H'' as [H1'' H2'']. apply rev_inj in H1''.
     split. assumption.
     split. assumption.   
     simpl in H6. rewrite eq in H6. rewrite String.eqb_refl in H6. simpl in H6. symmetry. assumption.
  -- simpl in H'. rewrite eq in H'. discriminate.
Qed.

(* Lemma that states that when a list can be expressed as the concatenation of two other lists, then the list
   appended on the back of the first is a suffix of their concatenation. *)
Lemma suffix_app_pattern : forall l' l'',  suffix (l'' ++ l') l' = true.
Proof.
intros l' l''. generalize dependent l'. induction l''. intros l'.
- simpl. apply suffix_refl.
- simpl. destruct l'.
  -- reflexivity.
  -- destruct (a =? s).
     --- destruct (list_str_equal (l'' ++ s :: l') l').
         + reflexivity.
         + apply IHl''.
      --- apply IHl''.
Qed.

 
(*  Lemma that states that when two enumeration nodes are related to each other with their list difference 
    being a non-empty list, then either of the successors of the parent node is also an ancestor of the node with whom 
    its parent is related. 
*)
Lemma related_enumerations_diff: 
      forall {n' h : string} {nxt' nxt'' prv' prv'' t : list string} {v' v'' : valuation} 
      (enum : related_enumerations (n'::nxt') prv' v' nxt'' prv'' v''), 
      list_diff (n'::nxt') nxt'' = h :: t -> related_enumerations nxt' (n'::prv') v' nxt'' prv'' v'' \/
      related_enumerations nxt' (n'::prv') (override n' v') nxt'' prv'' v''. 
Proof.
intros n' h nxt' nxt'' prv' prv'' t v' v'' H H'.
unfold related_enumerations in H. destruct H as [H1 H]. destruct H as [H2 H]. destruct H as [H3 H]. destruct H as [H4 H]. destruct H as [H5 H6].
unfold related_enumerations. destruct nxt'' as [|n'' nxt'''] eqn:eq1.
- simpl in H'. simpl in H6. injection H' as H'. subst. destruct H6.
  -- right. split.
     --- rewrite app_nil_r in H3. symmetry in H3. apply rev_eq_app in H3. 
         rewrite rev_involutive in H3. simpl in H3. rewrite <- app_assoc in H3. subst.
         apply suffix_app_pattern.
     --- split. apply suffix_nil.
         split. simpl. rewrite <- app_assoc. assumption.
         split. simpl. rewrite <- app_assoc. simpl. assumption.
         split. assumption. rewrite list_diff_nil. assumption.
  -- left. split.
     --- rewrite app_nil_r in H3. symmetry in H3. apply rev_eq_app in H3. 
         rewrite rev_involutive in H3. simpl in H3. rewrite <- app_assoc in H3. subst.
         apply suffix_app_pattern.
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
                        specialize (suffix_replace nxt' (n'' :: nxt''') H') as H''. destruct H'' as [c]. rewrite H0 in H3. rewrite app_assoc in H3. specialize (app_inv_tail (n'' :: nxt''') ((rev prv' ++ [h]) ++ c) (rev prv'') H3) as H3'. 
                        rewrite <- app_assoc in H3'. simpl in H3'. apply (f_equal (@rev _)) in H3'.
                        rewrite rev_app_distr in H3'.  repeat rewrite rev_involutive in H3'. rewrite <- H3'. simpl. rewrite <- app_assoc. simpl. 
                        apply suffix_app_pattern.
         split. eapply suffix_heads_diff. apply H2. apply String.eqb_neq in eq2. apply eq2.
         split. simpl. rewrite <- app_assoc. simpl. assumption.
         split. simpl. rewrite <- app_assoc. simpl. assumption.
         split. simpl. assumption.
         assumption.
     --- left. split.  apply String.eqb_neq in eq2. specialize (suffix_heads_diff h nxt' n'' nxt''' H2 eq2) as H'. 
                        assert (eq3: rev prv' ++ h :: nxt' = (rev prv' ++ [h]) ++ nxt'). { rewrite <- app_assoc. simpl. reflexivity. } rewrite eq3 in H3.
                        specialize (suffix_replace nxt' (n'' :: nxt''') H') as H''. destruct H'' as [c]. rewrite H0 in H3. rewrite app_assoc in H3. specialize (app_inv_tail (n'' :: nxt''') ((rev prv' ++ [h]) ++ c) (rev prv'') H3) as H3'. 
                        rewrite <- app_assoc in H3'. simpl in H3'. apply (f_equal (@rev _)) in H3'.
                        rewrite rev_app_distr in H3'.  repeat rewrite rev_involutive in H3'. rewrite <- H3'. simpl. rewrite <- app_assoc. simpl. 
                        apply suffix_app_pattern.
         split. eapply suffix_heads_diff. apply H2. apply String.eqb_neq in eq2. apply eq2.
         split. simpl. rewrite <- app_assoc. simpl. assumption.
         split. simpl. rewrite <- app_assoc. simpl. assumption.
         split. simpl. assumption.
         assumption.
Qed.      

(* The lemma `organic_enumeration_reach` lies in the core of our proof of completeness of the solver.
It states that between two enumerations that are related to each other, the preceding enumeration
either exits earlier because a valuation was found which satisfies the formula, OR returns the same
result with its successor.

We say that two relations are related to each other when the proposition `related_enumerations` holds 
for those two enumerations. That proposition is essentially an invariant condition that holds between
any two 'related' enumerations. *)    
Lemma organic_enumeration_reach : forall f nxt' prv' v' nxt'' prv'' v'',
                                  related_enumerations nxt' prv' v' nxt'' prv'' v'' ->
                                  enumerate f nxt' prv' v' = enumerate f nxt'' prv'' v'' \/
                                  exists v''', enumerate f nxt' prv' v' = Some v'''.
Proof.
induction nxt' as [|n' nxt']; intros prv' v' nxt'' prv'' v'' H.
- destruct (list_diff [] nxt'') eqn:eq1.
  (* Use list_diff nxt' nxt'' = [] to prove that nxt' = nxt'' *)
  -- apply (@related_enumerations_refl [] prv' v' nxt'' prv'' v'') in H. 
     destruct H as [H1 H]. destruct H as [H2 H3]. subst. left. reflexivity.
     assumption.
  -- simpl in eq1. destruct nxt'' as [|n'' nxt'''] eqn:eq2; discriminate.
- destruct (list_diff (n' :: nxt') nxt'') eqn:eq1.
   (* 
    Case 1: If the difference between the enumerations is [], as before, it's implied that the two enumerations are identical
            thus proving the goal is the same as it was in the base case.
    Case 2: In the case where the difference is greater than [], the Lemma related_enumerations_diff can be applied which expresses that 
            either of the successors of the enumeration instance of the inductive hypothesis is a successor of the enumeration
            in the goal. We can then use the inductive hypothesis on that instance to either get an assignment that satisfies
            the formula or equality between one of the enumerations in the goal. By destructing the enumerations in the goal 
            we conclude that either one of the enumerations leads to an assignment that satisfies the formula or both of them
            are none, satisfying the equality branch in the goal.
    *)
  -- apply (@related_enumerations_refl (n' :: nxt') prv' v' nxt'' prv'' v'') in H. 
     destruct H as [H1 H]. destruct H as [H2 H3]. subst. left. reflexivity.
     assumption.
  -- specialize (@related_enumerations_diff n' s nxt' nxt'' prv' prv'' l v' v'' H eq1) as EDG.
     destruct EDG.
     --- apply IHnxt' in H0. unfold enumerate.
         (* The enumeration in the goal might correspond to a valuation that satisfies the formula*)
         destruct (interp v' f).
         + right. eexists. reflexivity.
         + fold enumerate. destruct H0.
           ++ destruct (enumerate f nxt' (n' :: prv') v').
              +++ simpl. right. eexists. reflexivity.
              +++ simpl. destruct (enumerate f nxt' (n' :: prv') (override n' v')).
                  * right. eexists. reflexivity.
                  * left. subst. rewrite <- H0. reflexivity.
           ++ destruct H0 as [v''' H0]. right. eexists. rewrite H0. simpl. reflexivity.
     --- apply IHnxt' in H0. unfold enumerate.
         (* The enumeration in the goal might correspond to a valuation that satisfies the formula*)
         destruct (interp v' f).
         + right. eexists. reflexivity.
         + fold enumerate. destruct H0.
           ++ destruct (enumerate f nxt' (n' :: prv') v').
              +++ simpl. right. eexists. reflexivity.
              +++ simpl. destruct (enumerate f nxt' (n' :: prv') (override n' v')).
                  * right. eexists. reflexivity.
                  * left. subst. rewrite <- H0. reflexivity.
           ++ destruct H0 as [v''' H0]. right. rewrite H0. simpl. 
              destruct (enumerate f nxt' (n' :: prv') v'); simpl; eexists; reflexivity.
Qed.


Lemma inapp_left : forall {v' v'' : valuation} {x y : list string}, (forall vr, In vr (x ++ y) -> v' vr = v'' vr) -> (forall vr, In vr x -> v' vr = v'' vr).
Proof.
intros v' v'' x y H.
induction x.
- simpl in H. simpl. intros vr H'. contradiction.
- intros vr H'. specialize (H vr). specialize (in_or_app (a::x) y vr (or_introl H')) as H''. apply H in H''. assumption.
Qed.

Lemma inapp_right : forall {v' v'' : valuation} {x y : list string}, (forall vr, In vr (x ++ y) -> v' vr = v'' vr) -> (forall vr, In vr y -> v' vr = v'' vr).
Proof.
intros v' v'' x y H.
induction y.
- simpl in H. simpl. intros vr H'. contradiction.
- intros vr H'. specialize (H vr). specialize (in_or_app x (a::y) vr (or_intror H')) as H''. apply H in H''. assumption.
Qed.

(* Lemma that states that when two valuations assign the same truth value to all the variables in the domain of a formula,
   then the truth value of the formula under the interpretations of their valuations are equal. 
   
   This lemma is essential in proving that any valuation and its sanitized counterpart will produce equal interpretations. *)
Lemma valuation_domain_relevance : forall f v' v'', (forall vr, In vr (vars_of_form f) -> v' vr = v'' vr) -> interp v' f = interp v'' f.
Proof.
intros f v' v'' H.
induction f.
- simpl. simpl in H. specialize (H s). destruct H.
 -- left. reflexivity.
 -- reflexivity.
- simpl. reflexivity.
- simpl. reflexivity.
- simpl. simpl in H. assert (H' : forall vr : string, In vr (vars_of_form f1 ++ vars_of_form f2) -> v' vr = v'' vr).
                     {
                        intro vr.
                        rewrite <- nodup_In.
                        apply H.
                     }
specialize (inapp_left H')  as L. apply IHf1 in L.
specialize (inapp_right H') as R. apply IHf2 in R.
rewrite L. rewrite R.
reflexivity.
- simpl. simpl in H. assert (H' : forall vr : string, In vr (vars_of_form f1 ++ vars_of_form f2) -> v' vr = v'' vr).
                     {
                        intro vr.
                        rewrite <- nodup_In.
                        apply H.
                     }
specialize (inapp_left H')  as L. apply IHf1 in L.
specialize (inapp_right H') as R. apply IHf2 in R.
rewrite L. rewrite R.
reflexivity.
- simpl. simpl in H. assert (H' : forall vr : string, In vr (vars_of_form f1 ++ vars_of_form f2) -> v' vr = v'' vr).
                     {
                        intro vr.
                        rewrite <- nodup_In.
                        apply H.
                     }
specialize (inapp_left H')  as L. apply IHf1 in L.
specialize (inapp_right H') as R. apply IHf2 in R.
rewrite L. rewrite R.
reflexivity.
- simpl. simpl in H. assert (H' : forall vr : string, In vr (vars_of_form f) -> v' vr = v'' vr).
                     {
                        intro vr.
                        rewrite <- nodup_In.
                        apply H.
                     }
apply IHf in H'. rewrite H'. reflexivity.
Qed.

(* Auxiliary lemma used to short circuit `sanitize_aux` without having to evaluate the values of its recursive calls.
   in case the valuation being sanitized assignes the variable being queried to true. *)
Lemma sanitize_aux_short_circuit : forall v' v'' c vr, sanitize_aux v' v'' c vr = v'' vr || sanitize_aux v' v'' c vr.
intros v' v'' c. generalize dependent v'. generalize dependent v''. induction c; intros v'' v' vr.
- simpl. destruct (v'' vr); simpl; reflexivity.
- simpl. destruct (v' a) eqn:eq; simpl.
  -- specialize (IHc (override a v'') v' vr) as H. destruct (a =? vr) eqn:eq1.
     --- simpl in H. rewrite H. unfold override.  rewrite eq1. simpl. rewrite Bool.orb_true_r. reflexivity.
     --- rewrite H. unfold override. rewrite eq1. rewrite orb_assoc. rewrite orb_diag. reflexivity.
  -- specialize (IHc v'' v' vr). apply IHc.
Qed.

(* Auxiliary lemma that states that once a valuation has been created via `sanitize_aux` which assigns the true truth 
   value to some variable, that variable will always be true under that valuation. *)
Lemma sanitize_aux_override_true : forall v' v'' c vr, sanitize_aux v' (override vr v'') c vr = true.
Proof.
intros v' v'' c vr.
specialize (sanitize_aux_short_circuit v' (override vr v'') c vr) as H.
rewrite H. unfold override. rewrite String.eqb_refl. simpl. reflexivity.
Qed.

Lemma sanitize_aux_remove_override : forall v' v'' a c vr, sanitize_aux v' (override a v'') c vr = 
                                                           override a v'' vr || sanitize_aux v' v'' c vr.
Proof.
intros v' v'' a c. 
generalize dependent v'. generalize dependent v''. generalize dependent a.
induction c; intros a' v'' v' vr.
- simpl. unfold override. destruct (a' =? vr).
  -- simpl. reflexivity.
  -- rewrite orb_diag. reflexivity.
- simpl. destruct (v' a) eqn:eq; simpl.
  -- specialize (IHc a (override a' v'') v' vr) as H. rewrite H.
     specialize (IHc a v'' v' vr) as H'. rewrite H'.
     rewrite orb_assoc. unfold override. destruct (a =? vr).
     --- rewrite orb_true_l. rewrite  orb_true_r. simpl. reflexivity.
     --- destruct (a' =? vr) eqn:eq2.
         + simpl. reflexivity.
         + specialize (IHc a' v'' v' vr) as H''. unfold override in H''. rewrite H''. rewrite eq2. rewrite orb_assoc. reflexivity.
   -- apply IHc.
Qed.

Lemma sanitize_aux_target_false : forall v' c vr, v' vr = false -> sanitize_aux v' empty_valuation c vr = false.
Proof.
intros v' c vr.
generalize dependent v'. induction c; intros v' H.
- simpl. unfold empty_valuation. reflexivity.
- simpl. destruct (v' a) eqn:eq1; simpl.
  -- rewrite sanitize_aux_remove_override. unfold override.
     destruct (a =? vr) eqn:eq2.
     --- apply String.eqb_eq in eq2. subst. rewrite eq1 in H. discriminate.
     --- unfold empty_valuation. simpl. apply IHc. assumption.
  -- apply IHc. assumption.
Qed.

(* Lemma that defines sanitize_aux propositionally. *)
Lemma sanitize_aux_def : forall c vr v', In vr c -> v' vr = sanitize_aux v' empty_valuation c vr.
Proof.
induction c; intros vr v' H.
- simpl in H. contradiction.
- simpl. destruct (v' a) eqn:eq. simpl in H.
  -- destruct H; simpl.
     --- subst. symmetry. rewrite eq. apply sanitize_aux_override_true. 
     --- rewrite sanitize_aux_remove_override. unfold override. destruct (a =? vr) eqn:eq1.
         + apply String.eqb_eq in eq1. subst. simpl. assumption.
         + simpl. apply IHc. assumption.
  -- simpl.  destruct H.
     --- subst. specialize (sanitize_aux_target_false v' c vr eq) as H'. symmetry. rewrite eq. apply H'.
     --- apply IHc. assumption.
Qed.

(* Lemma that defines sanitize propositionally. *)
Lemma sanitize_preserves_variables : forall f v' vr, In vr (vars_of_form f) -> v' vr = sanitize v' f vr.
Proof.
intros f v' vr H.
unfold sanitize.
specialize (sanitize_aux_def (vars_of_form f) vr v' H) as H'. apply H'.
Qed.

(* Lemma which states that the interpretation of a formula produced by some valuation is equal 
   with the interpretation that uses its sanitized counterpart. *)
Lemma interp_eq_sanitized_interp : forall f v', interp v' f = interp (sanitize v' f) f.
Proof.
intros f v'.
specialize (sanitize_preserves_variables f v') as H.
specialize (valuation_domain_relevance f v' (sanitize v' f) H) as H'.
assumption.
Qed.

(* Lemma which states that for all intermediate sanitized valuations constructed during a call to `sanitize_aux`,
   there exists a succesor valuation. *)
Lemma ordered_by_sanitize : forall v' v'' c, exists v''', related_valuations v' v''' c /\ sanitize_aux v'' v' c = v'''.
Proof.
intros v' v'' c. generalize dependent v'. generalize dependent v''. 
induction c; intros v' v''.
- simpl. eexists. split.
  reflexivity.
  reflexivity.
- simpl. destruct (v' a); simpl.
  -- specialize (IHc v' (override a v'')). destruct IHc as [v''']. destruct H as [H1 H2]. 
     exists v'''. split.
     left. assumption.
     assumption.
  -- specialize (IHc v' v''). destruct IHc as [v''']. destruct H as [H1 H2]. 
     exists v'''. split.
     right. assumption.
     assumption.
Qed.

(* Lemma which states that for all valuation there's a sanitized counterpart with respect to some formula. *)
Lemma fully_sanitized : forall f v', exists v'', sanitized v'' f /\ sanitize v' f = v'' .
Proof.
intros f v'.
unfold sanitized. unfold sanitize. 
specialize (ordered_by_sanitize empty_valuation v' (vars_of_form f)) as H. destruct H as [v''' H].
exists v'''. apply H.
Qed.

(* Auxiliary lemma which states that a valuation is always related with its sanitized counterpart under any set of variables. *)
Lemma initial_valuation_aux : forall v' v'' c, related_valuations v'' (sanitize_aux v' v'' c) c.
Proof.
intros v' v'' c. generalize dependent v''.  generalize dependent v'. induction c; intros v' v''.
- simpl. reflexivity.
- simpl. destruct (v' a) eqn:eq; simpl.
  -- specialize (IHc v' (override a v'')) as H. left. apply H.
  -- right. apply IHc.
Qed.

(* A specialization of the lemma 'initial_valuation_aux' which states that the initial valuation (empty valuation) succeeds 
   any valuation that can be constructed by a call to enumerate. *)
Lemma initial_valuation : forall v' f, related_valuations empty_valuation (sanitize v' f) (vars_of_form f).
Proof.
intros v' f.
unfold sanitize. apply initial_valuation_aux.
Qed.

(* Lemma which states that when an element `c` does not belong to a list, 
   then checking whether all elements of that list are not equal to c is true. *)
Lemma not_in_implies_list_str_forall_diff : forall c l, ~ In c l -> list_str_forall l (fun x : string => negb (c =? x)) = true.
Proof.
intros c. induction l; intros H.
- simpl. reflexivity.
- simpl in H. unfold not in H. simpl. destruct (c =? a) eqn:eq; simpl.
  -- apply String.eqb_eq in eq. exfalso. apply H. left. symmetry. assumption.
  -- apply String.eqb_neq in eq. (* AI *) pose proof (fun H' => H (or_intror H')) as H' (* / AI *). unfold not in IHl. apply IHl in H'. assumption.
Qed.

(* Lemma which connects rocq's standard library's definition of element uniqueness with the definition of this project. *)
Lemma nodup_implies_list_str_all_unique : forall c, list_str_all_unique_aux (nodup string_dec c) = true.
induction c.
- simpl. unfold list_str_all_unique. simpl. reflexivity.
- simpl. destruct (in_dec string_dec a c) as [L | R] eqn:eq.
  -- assumption.
  -- unfold list_str_all_unique_aux. unfold list_str_all_unique_aux. (* AI *) pose proof (fun H' => R (proj1 (nodup_In string_dec c a) H')) as R' (* / AI *). specialize (not_in_implies_list_str_forall_diff a (nodup string_dec c) R') as H.
     rewrite H. simpl. apply IHc.
Qed.

(* Lemma which states that `vars_of_form` returns a list of unique variables. *)
Lemma vars_of_form_all_unique : forall f, list_str_all_unique (vars_of_form f).
Proof.
intros f. 
induction f.
- simpl. reflexivity.
- simpl. reflexivity.
- simpl. reflexivity.
- simpl. apply nodup_implies_list_str_all_unique.
- simpl. apply nodup_implies_list_str_all_unique.
- simpl. apply nodup_implies_list_str_all_unique.
- simpl. apply nodup_implies_list_str_all_unique.
Qed.

(* Lemma which states that enumerate is complete, meaning that if formula f is satisfiable then a call to enumerate 
   with arguments that corresond to the root enumeration state will always return a valuation (under which the formula is true). *)
Lemma enumerate_complete : forall f, satisfiable f -> exists v'', enumerate f (vars_of_form f) [] empty_valuation = Some v''.
Proof.
intros f H.  unfold satisfiable in H. destruct H as [v' H]. rewrite interp_eq_sanitized_interp in H.
specialize (organic_enumeration_reach f (vars_of_form f) [] empty_valuation [] (rev (vars_of_form f)) (sanitize v' f)) as H'.
destruct H'.
- unfold related_enumerations. 
  split. apply suffix_nil.
  split. apply suffix_nil.
  split. simpl. rewrite rev_involutive. rewrite app_nil_r. reflexivity.
  split. simpl. apply vars_of_form_all_unique.
  split. rewrite rev_involutive. rewrite app_nil_r.  apply vars_of_form_all_unique.
  rewrite list_diff_nil. apply initial_valuation.
- unfold enumerate in H0. rewrite H in H0. fold enumerate in H0. eexists. apply H0.
- assumption.
Qed.

(* Lemma which utilizes the previously defined `enumerate_complete` lemma to prove that `solver` is complete.*)
Lemma solver_complete : forall f, satisfiable f -> solver f = true.
Proof.
intros f H.
unfold solver. unfold find_valuation.
specialize (@enumerate_complete f H) as H'. destruct H' as [v' H']. rewrite H'. reflexivity.
Qed.

(* Proof that an unoptimised formula and its optimised counterpart have the same truth value under all interpretations.
   This lemma will be used to prove soundness and completeness of the optimised solver. *)
Lemma opt_semantic_equivalence : forall f v', interp v' (optimise f) = interp v' f.
Proof.
induction f; intro v'.
- simpl. reflexivity.
- simpl. reflexivity.
- simpl. reflexivity.
- simpl. destruct (optimise f1); destruct (optimise f2); simpl; 
  simpl in IHf1; simpl in IHf2; specialize (IHf1 v'); specialize (IHf2 v'); 
  try rewrite <- IHf1; try rewrite <- IHf2; try rewrite Bool.andb_false_r; try rewrite Bool.andb_true_r; simpl; try reflexivity.
- simpl. destruct (optimise f1); destruct (optimise f2); simpl; 
  simpl in IHf1; simpl in IHf2; specialize (IHf1 v'); specialize (IHf2 v'); 
  try rewrite <- IHf1; try rewrite <- IHf2; simpl; try rewrite orb_true_r; try rewrite Bool.orb_false_r; try reflexivity.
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

Lemma solver_opt_sound : forall f, solver (optimise f) = true -> satisfiable f.
Proof.  
intro f.
- unfold solver. unfold satisfiable. destruct (find_valuation (optimise f)) as [] eqn:eq1.
 -- intros _. apply find_valuation_sound in eq1. eexists. rewrite opt_semantic_equivalence in eq1. apply eq1.
 -- intros. discriminate.
Qed.

Lemma solver_opt_complete : forall f, satisfiable f -> solver (optimise f) = true.
intros f H.
unfold satisfiable in H. destruct H as [v' H]. specialize (@opt_semantic_equivalence f v') as H'.
specialize (@interp_eq_sanitized_interp (optimise f) v') as H''. rewrite H'' in H'. rewrite <- H' in H.
clear H' H''.
assert (H' : satisfiable (optimise f)). { unfold satisfiable. exists (sanitize v' (optimise f)). apply H. }
apply solver_complete. apply H'.
Qed. 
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

Lemma solver_opt_sound : forall f, solver (optimise f) = true -> satisfiable f.
Proof. Admitted.
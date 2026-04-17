From Stdlib Require Import List.
From Stdlib Require Import Sets.Ensembles.

From ReverseMaths Require Import ListAux.
From ReverseMaths Require Import Choice.

Inductive direct_ext {A : Type} : list A -> list A -> Prop :=
| is_ext : forall (a : A) (l : list A), direct_ext l (a :: l).

Definition extending_list {A : Type} : Ensemble (nat -> list A) :=
  compat_seq direct_ext.

Definition direct_extr {A : Type} (l l' : list A) (p : direct_ext l l') : A.
Proof.
  induction l'. exfalso. inversion p. exact a.
Defined.

Lemma direct_extr_ext {A : Type} :
  forall (l : list A) (a : A) (p : direct_ext l (a :: l)),
    direct_extr l (a :: l) p = a.
Proof.
  intros.
  now unfold direct_extr.
Qed.

Definition restriction_seq {A : Type} : Ensemble (nat -> list A) :=
  fun α => extending_list α /\ α 0 = nil.

Definition unrestrict_seq {A : Type} (α : nat -> list A)
  (p : restriction_seq α) : nat -> A.
Proof.
  intro n. apply (direct_extr (α n) (α (S n))). apply (proj1 p).
Defined.

Proposition restr_unrestr : forall (A : Type) (α : nat -> list A)
                                   (p : restriction_seq α),
  forall n : nat, α n = (unrestrict_seq α p ↾ n).
Proof.
  intros A α p n. induction n.
  - simpl. apply (proj2 p).
  - assert (exists (a : A), α (S n) = a :: α n).
    destruct (proj1 p n). exists a. reflexivity.
    destruct H as [a e]. rewrite e.
    simpl. rewrite IHn. f_equal. unfold unrestrict_seq.
    destruct (proj1 p n). symmetry. inversion e. apply direct_extr_ext.
Qed.

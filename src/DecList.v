From Stdlib Require Import Logic.Decidable.
From Stdlib Require Import Nat.
From Stdlib Require Import List.
From Stdlib Require Import Sets.Ensembles.

Definition Δ₁1 {A : Type} (P : Ensemble A) : Prop :=
  forall a : A, decidable (In A P a).

Definition Δ₁2 {A B : Type} (R : Ensemble (A * B)) : Prop :=
  forall (a : A) (b : B), decidable (In (A * B) R (a, b)).

Definition Σ₁1 {A : Type} (P : Ensemble A) : Prop :=
  exists R : Ensemble (A * nat),
    Δ₁2 R /\ (forall a : A, In _ P a <-> exists n : nat, In _ R (a, n)).

Definition Π₁2 {A : Type} (P : Ensemble A) : Prop :=
  exists R : Ensemble (A * nat),
    Δ₁2 R /\ (forall a : A, In _ P a <-> forall n : nat, In _ R (a, n)).

Definition list_n {A : Type} (n : nat) : Ensemble (list A) :=
  fun l => length l = n.

Inductive forall_l {A : Type} (P : Ensemble A) : Ensemble (list A) :=
| forall_nil : forall_l P nil
| forall_cons : forall {l : list A} {a : A},
    forall_l P l -> P a -> forall_l P (a :: l).

Definition is_finite_set (A : Type) (P : Ensemble A) : Prop :=
  exists l : list A, forall a : A, In A P a <-> List.In a l.

Theorem finite_subset_list_n : forall {A : Type} (P : Ensemble A) (n : nat),
    is_finite_set A P -> is_finite_set (list A) (Intersection _ (list_n n) (forall_l P)).
Proof.
  intros. induction n.
  - exists (nil :: nil). intro l. split.
    -- intro. destruct H0. unfold list_n, In in H0.
       unfold In in H1. case x eqn:e. simpl; left; reflexivity. inversion H0.
    -- unfold In, In, List.In. intro. destruct H0. rewrite <- H0.
       apply Intersection_intro. unfold In, list_n. reflexivity.
       unfold In; apply forall_nil. inversion H0.
  - destruct IHn as [ l H0 ]. admit.
Admitted.

Definition list_subset {A : Type} (E : Ensemble A) : Ensemble (list A)

Definition forall_list_n {A : Type} (P : list A -> Prop) (n : nat) : Prop :=
  forall (l : list A), list_n n l -> P l.

Definition exists_list_n {A : Type} (P : list A -> Prop) (n : nat) : Prop :=
  exists (l : list A), list_n n l /\ P l.

Theorem not_forall_exists_n : forall {A : Type} (P : list A -> Prop) (n : nat),
    ~ forall_list_n P n <-> exists_list_n (fun a => ~ P a) n.
Proof.
  intros.

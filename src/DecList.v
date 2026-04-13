From Stdlib Require Import Logic.Decidable.
From Stdlib Require Import Nat.
From Stdlib Require Import List.

Definition Δ₁1 {A : Type} (P : A -> Prop) : Prop :=
  forall a : A, decidable (P a).

Definition Δ₁2 {A B : Type} (R : A -> B -> Prop) : Prop :=
  forall (a : A) (b : B), decidable (R a b).

Definition Σ₁1 {A : Type} (P : A -> Prop) : Prop :=
  exists R : A -> nat -> Prop,
    Δ₁2 R /\ (forall a : A, P a <-> exists n : nat, R a n).

Definition Π₁2 {A : Type} (P : A -> Prop) : Prop :=
  exists R : A -> nat -> Prop,
    Δ₁2 R /\ (forall a : A, P a <-> forall n : nat, R a n).

Definition ListN {A : Type} (n : nat) (l : list A) : Prop :=
  length l = n.


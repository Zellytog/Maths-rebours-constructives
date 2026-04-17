From Stdlib Require Import Logic.Decidable.
From Stdlib Require Import Nat.
From Stdlib Require Import List.
From Stdlib Require Import Sets.Ensembles.

Notation "a ∈ P" := (Ensembles.In _ P a) (at level 80).
Notation "a ∈ₗ l" := (List.In a l) (at level 80).

Definition Δ₁ {A : Type} (P : Ensemble A) : Prop :=
  forall a : A, decidable (a ∈ P).

Definition Σ₁ {A : Type} (P : Ensemble A) : Prop :=
  exists R : Ensemble (A * nat),
    Δ₁ R /\ (forall a : A, a ∈ P <-> exists n : nat, (a, n) ∈ R).

Definition Π₁ {A : Type} (P : Ensemble A) : Prop :=
  exists R : Ensemble (A * nat),
    Δ₁ R /\ (forall a : A, a ∈ P <-> forall n : nat, (a, n) ∈ R).

Definition discrete (A : Type) : Prop :=
  forall a b : A, decidable (a = b).

Definition list_n {A : Type} (n : nat) : Ensemble (list A) :=
  fun l => length l = n.

Inductive forall_l {A : Type} (P : nat -> Ensemble A) : Ensemble (list A) :=
| forall_nil : forall_l P nil
| forall_cons : forall {l : list A} {a : A},
     P (length l) a -> forall_l P l -> forall_l P (a :: l).

Theorem dec_forall_l : forall {A : Type} (P : nat -> Ensemble A),
    (forall n : nat, Δ₁ (P n)) -> Δ₁ (forall_l P).
Proof.
  intros A P dP. intro l; induction l.
  - unfold In; simpl. left. apply forall_nil.
  - unfold In; unfold In in IHl. destruct IHl as [Pl | nPl].
    + destruct (dP (length l) a) as [Pa | nPa].
      ++ left. apply (forall_cons _ Pa Pl).
      ++ right. intro Pal. inversion Pal. subst. apply nPa. apply H1.
    + right. intro Pal. inversion Pal. apply (nPl H2).
Qed.

Theorem forall_l_forall_list : forall {A : Type} (P : Ensemble A) (l : list A),
    forall_l (fun _ => P) l <-> (forall a : A, a ∈ₗ l -> a ∈ P).
Proof.
  intros A P l; induction l.
  - split. intro. intros a fa. inversion fa.
    intro. apply forall_nil.
  - split.
    + intro Pal. intros b bal. inversion bal. rewrite <- H. inversion Pal.
      apply H2. inversion Pal. apply IHl. apply H3. apply H.
    + intro Pal. apply forall_cons. apply Pal. simpl. left; reflexivity.
      apply IHl. intros b bl. apply Pal. apply in_cons. apply bl.
Qed.

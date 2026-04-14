From Stdlib Require Import List.
From Stdlib Require Import Sets.Ensembles.

From ReverseMaths Require Import ListAux.

Definition PreTree (A : Type) : Type := Ensemble (list A).

Notation "a ∈ P" := (In _ P a) (at level 80).

Definition is_tree {A : Type} (T : PreTree A) : Prop :=
  forall l l' : list A, l ≼ l' -> l' ∈ T -> l ∈ T.

Definition Tree (A : Type) : Type := { T : PreTree A | is_tree T }.

Definition is_infty {A : Type} (T : PreTree A) : Prop :=
  forall n : nat, exists l : list A, length l = n /\ l ∈ T.

Definition is_mono {A : Type} (M : PreTree A) : Prop :=
  forall l l' : list A, l ≼ l' -> l ∈ M -> l' ∈ M.

Definition TreeIfication {A : Type} (T : PreTree A) : PreTree A :=
  fun l => exists l' : list A, l' ∈ T /\ l ≼ l'.

Theorem is_tree_tree : forall {A : Type} (T : PreTree A),
    is_tree (TreeIfication T).
Proof.
  intros A T. unfold is_tree, TreeIfication, In. intros l l' ll' l'T.
  destruct l'T as [l'' [Tl' l'l'']]. exists l''.
  apply (conj Tl' (pref_trans ll' l'l'')).
Qed.

Definition PreTree_to_Tree {A : Type} (T : PreTree A) : Tree A :=
  exist _ (TreeIfication T) (is_tree_tree T).

From Stdlib Require Import List.

Inductive prefix {A : Type} : list A -> list A -> Prop :=
| pref_refl : forall l, prefix l l
| pref_cons : forall (a : A) (l l' : list A),
    prefix l l' -> prefix l (a :: l').

Notation "l ≼ l'" := (prefix l l') (at level 80).

Theorem pref_trans {A : Type} :
  forall {l : list A} {l' : list A} {l'' : list A},
    l ≼ l' -> l' ≼ l'' -> l ≼ l''.
Proof.
  intros l l' l'' ll' l'l''. induction l'l''.
  - apply ll'.
  - apply pref_cons. apply IHl'l''. apply ll'.
Qed.

Theorem pref_to_decomp {A : Type} :
  forall l l' : list A, l ≼ l' -> exists l'' : list A, l' = l'' ++ l.
Proof.
  intros l l' ll'. induction ll'.
  - exists nil. reflexivity.
  - destruct IHll' as [l'' e]. exists (a :: l''). simpl; rewrite e.
    reflexivity.
Qed.
  
Theorem pref_antisym {A : Type} :
  forall l l' : list A, l ≼ l' -> l' ≼ l -> l = l'.
Proof.
  intros l l' ll' l'l. apply pref_to_decomp in ll'. apply pref_to_decomp in l'l.
  destruct ll' as [l0 e0]; destruct l'l as [l1 e1].
  rewrite e0 in e1. rewrite <- (app_nil_l l) in e1.
  rewrite app_assoc in e1. rewrite app_assoc in e1.
  rewrite app_inv_tail_iff  in e1. rewrite app_nil_r in e1.
  symmetry in e1. apply app_eq_nil in e1. destruct e1 as [e1 e2].
  rewrite e2 in e0. simpl in e0; symmetry in e0. apply e0.
Qed.

Theorem pref_nil {A : Type} : forall (l : list A), nil ≼ l.
Proof.
  intro l. induction l.
  - apply pref_refl.
  - apply pref_cons; apply IHl.
Qed.

Theorem pref_concat_r {A : Type} :
  forall {l : list A} {l' : list A},
    l ≼ l' -> forall (l'' : list A), l ++ l'' ≼ l' ++ l''.
Proof.
  intros l l' ll' l''. induction ll'.
  - apply pref_refl.
  - simpl; apply pref_cons; apply IHll'.
Qed.

Theorem pref_concat_l {A : Type} :
  forall {l : list A} {l' : list A},
    l ≼ l' -> forall l'' : list A, l ≼ l'' ++ l'.
Proof.
  intros l l' ll' l''. induction l''.
  - simpl. apply ll'.
  - simpl; apply pref_cons. apply IHl''.
Qed.

Fixpoint restr {A : Type} (α : nat -> A) (n : nat) : list A :=
  match n with
  | 0 => nil
  | S m => (α m) :: restr α m
  end.

Notation "α ↾ n" := (restr α n) (at level 90).

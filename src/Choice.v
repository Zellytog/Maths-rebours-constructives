From Stdlib Require Import Nat.
From Stdlib Require Import Bool.
From Stdlib Require Import Sets.Ensembles.
From Stdlib Require Import List.
From Stdlib Require Import Program.Equality.

From ReverseMaths Require Import ListAux.
From ReverseMaths Require Import Decidable.

Definition Tot {A : Type} (R : A -> A -> Prop) : Prop :=
  forall a : A, exists b : A, R a b.

Definition TotRelat {A : Type} (R : A -> A -> Prop) (P : Ensemble A) : Prop :=
  forall a : A, a ∈ P -> exists b : A, b ∈ P /\ R a b.

Definition compat_seq {A : Type} (R : A -> A -> Prop) : Ensemble (nat -> A) :=
  fun α => forall n : nat, R (α n) (α (S n)).

Definition DC : Prop :=
  forall (A : Type) (R : A -> A -> Prop),
    (exists a : A, True) -> Tot R -> exists α : nat -> A,
      compat_seq R α.

Definition SubBin {A : Type} (R : A -> A -> Prop) (P : Ensemble A) : Prop :=
  exists f : A -> bool -> A, forall a b : A,
    a ∈ P -> b ∈ P -> R a b -> b = f a true \/ b = f a false.

Definition DC₂ : Prop :=
  forall (A : Type) (R : A -> A -> Prop) (P : Ensemble A),
    Δ₁ (fun a => match a with (a,b) => R a b end) -> TotRelat R P ->
    SubBin R P -> forall a : A,
        a ∈ P ->
        exists α : nat -> A, α 0 = a /\ compat_seq R α.

Definition DC₂Relat (C : forall A : Type, Ensemble (A -> A -> Prop)) : Prop :=
  forall (A : Type) (R : A -> A -> Prop) (P : Ensemble A),
    R ∈ C A -> TotRelat R P -> SubBin R P ->
    forall a : A,
      a ∈ P ->
      exists α : nat -> A, α 0 = a /\ compat_seq R α.

Proposition DC₂isRelat :
  DC₂ <-> DC₂Relat (fun _ R => Δ₁ (fun a => match a with (a,b) => R a b end)).
Proof.
  apply iff_refl.
Qed.

Inductive TransClos {A : Type} (R : A -> A -> Prop) : A -> A -> Prop :=
| trans_R : forall {a b : A}, R a b -> TransClos R a b
| trans_step : forall {a b c : A},
    TransClos R a b -> R b c -> TransClos R a c.

Lemma TransClos_is_trans : forall (A : Type) (R : A -> A -> Prop),
  forall a b c : A,
    TransClos R a b -> TransClos R b c -> TransClos R a c.
Proof.
  intros A R a b c ab bc. induction bc as [b c bc| b c d bc cd ac].
  - exact (trans_step _ ab bc).
  - exact (trans_step _ (cd ab) ac).
Qed.

Inductive compat_list {A : Type} (R : A -> A -> Prop) (a : A) :
  Ensemble (list A) :=
| compat_one : compat_list R a (a :: nil)
| compat_step : forall {l : list A} {b c : A},
    compat_list R a (b :: l) -> R b c -> compat_list R a (c :: b :: l).

Lemma trans_to_list : forall (A : Type) (R : A -> A -> Prop) (a b : A),
    TransClos R a b -> exists l : list A, compat_list R a (b :: l).
Proof.
  intros A R a b ab. induction ab.
  - exists (a :: nil). apply compat_step. apply compat_one. trivial.
  - destruct IHab as [l Rbl]. exists (b :: l).
    apply compat_step. apply Rbl. trivial.
Qed.

Lemma compat_tail : forall (A : Type) (R : A -> A -> Prop) (a : A) (l : list A),
    compat_list R a l -> exists l' : list A, l = l' ++ (a :: nil).
Proof.
  intros A R a l Rl. induction Rl.
  - exists nil. simpl. reflexivity.
  - destruct IHRl as [l' Rl']. rewrite Rl'. exists (c :: l'); reflexivity.
Qed.

Definition push_val_seq {A : Type} (α : nat -> A) (a : A) (n : nat) : A :=
  match n with
  | 0 => a
  | S m => α m
  end.

Fixpoint add_list_seq {A : Type} (l : list A) (α : nat -> A) : nat -> A :=
  match l with
  | nil => α
  | a :: l' => add_list_seq l' (push_val_seq α a)
  end.

Lemma add_list_app : forall (A : Type) (l l' : list A) (α : nat -> A)
                            (n: nat),
    add_list_seq (l ++ l') α n = add_list_seq l' (add_list_seq l α) n.
Proof.
  intros. revert α; induction l; intro α. reflexivity.
  case n eqn : e. simpl. rewrite IHl. reflexivity.
  simpl. rewrite IHl. reflexivity.
Qed.

Lemma add_list_compat : forall (A : Type) (R : A -> A -> Prop) (a b : A)
                               (α : nat -> A) (l : list A),
    (forall n : nat, R (α n) (α (S n))) ->
    compat_list R a (b :: l) -> R b (α 0) ->
    (add_list_seq (b :: l) α 0 = a)
    /\ compat_seq R (add_list_seq (b :: l) α).
Proof.
  intros A R a b α l Rα Rl Rbα.
  revert α Rα Rbα; dependent induction Rl; intros.
  - split. reflexivity. intro n. simpl. case n eqn : e.
    simpl. apply Rbα. apply Rα.
  - split. (*destruct (IHRl b0 l0 (eq_refl) α Rα Rbα) as [bl0 Rbl].*)
    specialize (compat_tail A R a (b0 :: l0) Rl); intro HR.
    destruct HR as [l' decomp].
    rewrite decomp. rewrite (add_list_app _ (b :: l') (a :: nil)).
    simpl. reflexivity.
    assert (forall n : nat, R (push_val_seq α b n) (push_val_seq α b (S n))) as IH.
    intro m; case m eqn : e'. simpl. apply Rbα. apply Rα.
    destruct (IHRl b0 l0 (eq_refl) (push_val_seq α b) IH H) as [bla Rbl].
    intro n. apply Rbl.
Qed.

Proposition seq_to_add_list : forall (A : Type) (R : A -> A -> Prop) (a : A)
                                     (α : nat -> A),
    TransClos R a (α 0) -> (forall n : nat, R (α n) (α (S n))) ->
    exists β : nat -> A, β 0 = a /\ compat_seq R β.
Proof.
  intros.
  specialize (trans_to_list _ R a (α 0) H); intro H'; destruct H' as [l' Hl'].
  inversion Hl'. subst. exists α. split; [reflexivity|].
  unfold compat_seq. apply H0. subst.
  exists (add_list_seq (b :: l) α).
  apply add_list_compat. apply H0. apply H3.
  apply H4.
Qed.

Definition DC' : Prop :=
  forall (A : Type) (R : A -> A -> Prop),
    Tot R ->
    forall a : A, exists α : nat -> A,
      α 0 = a /\ compat_seq R α.

Theorem DCtoDC' : DC -> DC'.
Proof.
  intro dc. unfold DC'; intros.
  pose (B := { b : A | TransClos R a b }).
  pose (R' :=
          fun b0 c0 : B =>
            match b0, c0 with
            | exist _ b Rb, exist _ c Rc => R b c end).
  assert (Tot R') as TR'.
  intro b0. destruct b0 as [b Rb].
  destruct (H b) as [c bc].
  exists (exist _ c (trans_step _ Rb bc)).
  simpl. apply bc.
  assert (exists b : B, True).
  destruct (H a) as [b ab].
  exists (exist _ b (trans_R _ ab)). trivial.
  destruct (dc B R' H0 TR') as [β βR].
  pose (α := fun n => proj1_sig (β n)).
  apply (seq_to_add_list A R a α).
  exact (proj2_sig (β 0)). intro n.
  specialize (βR n). unfold R' in βR. unfold α.
  destruct (β n) as [b b0]; destruct (β (S n)) as [c c0].
  simpl. apply βR.
Qed.

Definition DC'' : Prop :=
  forall (A : Type) (R : A -> A -> Prop) (P : Ensemble A),
    TotRelat R P ->
    forall a : A, a ∈ P -> exists α : nat -> A,
        α 0 = a /\ compat_seq R α.

Theorem DC'toDC'' : DC' -> DC''.
Proof.
  intro dc. unfold DC''. intros A R P TRP a Pa.
  pose (B := { x : A | x ∈ P }).
  pose (R' :=
          fun b0 c0 : B =>
            match b0, c0 with
            | exist _ b Rb, exist _ c Rc => R b c end).
  assert (Tot R') as TR'.
  intro b0. destruct b0 as [b Pb].
  destruct (TRP b Pb) as [c [Pc Rbc]].
  exists (exist _ c Pc). simpl. apply Rbc.
  destruct (dc B R' TR' (exist _ a Pa)) as [α [α0 Rα]].
  pose (β := fun n => proj1_sig (α n)).
  exists β. split. unfold β. rewrite α0. reflexivity.
  intro n. specialize (Rα n). unfold R' in Rα.
  unfold β.
  destruct (α n) as [b b0]; destruct (α (S n)) as [c c0].
  simpl. apply Rα.
Qed.

Theorem DC''toDC : DC'' -> DC.
Proof.
  intro dc.
  unfold DC; intros.
  specialize (dc A R (fun _ => True)).
  assert (TotRelat R (fun _ => True)).
  intros a triv. destruct (H0 a) as [b Rab]. exists b.
  split; [trivial|exact Rab].
  destruct H as [a Ha].
  destruct (dc H1 a Ha) as [α [_ Hα]].
  exists α. apply Hα.
Qed.

Theorem DCequivDC'' : DC <-> DC''.
Proof.
  split. apply (fun x => DC'toDC'' (DCtoDC' x)). apply DC''toDC.
Qed.

Theorem DCequivDC' : DC <-> DC'.
Proof.
  split. apply DCtoDC'. rewrite DCequivDC''. apply DC'toDC''.
Qed.

Theorem DCtoDC₂ : DC -> DC₂.
Proof.
  rewrite DCequivDC''. intro dc. unfold DC₂; intros.
  apply (dc A R P H0 a H2).
Qed.

Definition ACωRel (C : Ensemble (Ensemble nat)) : Prop :=
  forall (P : nat -> Ensemble nat),
    (forall n : nat, P n ∈ C) -> (forall n : nat, exists m : nat, m ∈ P n) ->
    exists α : nat -> nat, forall n : nat, α n ∈ P n.

Definition ACωΠ1 : Prop := ACωRel Π₁.

Definition ACω : Prop :=
  forall (P : nat -> Ensemble nat),
    (forall n : nat, exists m : nat, m ∈ P n) ->
    exists α : nat -> nat, forall n : nat, α n ∈ P n.

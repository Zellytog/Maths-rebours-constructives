(*From Stdlib Require Import Nat.*)
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Sets.Ensembles.
From Stdlib Require Import Logic.Decidable.

From Stdlib Require Import Lia.

From ReverseMaths Require Import FinSet.
From ReverseMaths Require Import Decidable.

Definition is_fin_nat_pred (P : Ensemble nat) : Prop :=
  exists M : nat, forall n : nat, P n -> n < M.

Definition is_fin_nat_fam (P : nat -> Ensemble nat) : Prop :=
  forall n, is_fin_nat_pred (P n).

Definition is_width (P : nat -> Ensemble nat) (w : nat -> nat) : Prop :=
  forall n : nat, forall m : nat, P n m -> m < w n.

Proposition width_fin : forall (P : nat -> Ensemble nat) (w : nat -> nat),
    is_width P w -> is_fin_nat_fam P.
Proof.
  intros P w wP n. exists (w n). apply (wP n).
Qed.

Fixpoint aux_id_list (n m : nat) : list nat :=
  match m with
  | 0 => nil
  | S m' => n :: (aux_id_list (S n) m')
  end.

Lemma in_aux_id_list : forall (n m p : nat),
    p ∈ₗ aux_id_list n m <-> n <= p < m + n.
Proof.
  intros n m; revert n; induction m; intros n p; simpl.
  - split; [intro H; inversion H |].
    intro npn. apply (Nat.lt_irrefl n). destruct npn as [np pn].
    apply (Nat.le_lt_trans _ _ _ np pn).
  - split.
    + intro H; destruct H as [np | pid].
      ++ subst. split; [apply Nat.le_refl|]. apply le_n_S.
         apply Nat.le_add_l.
      ++ simpl in pid. specialize (IHm (S n) p).
         apply IHm in pid. destruct pid as [Snp pmSn].
         rewrite <- Nat.add_succ_comm in pmSn. simpl in pmSn.
         split; [| apply pmSn].
         apply (Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) Snp).
    + specialize (IHm (S n) p). intro H; destruct H as [np pSnm].
      destruct np; [left ; reflexivity |]. apply le_n_S in np.
      destruct IHm as [_ H]. rewrite <- Nat.add_succ_comm in H; simpl in H.
      specialize (H (conj np pSnm)).
      right. apply H.
Qed.
  
Definition id_list (n : nat) : list nat :=
  aux_id_list 0 n.

Lemma in_id_list : forall (n p : nat),
    p ∈ₗ id_list n <-> p < n.
Proof.
  intros n p. unfold id_list. rewrite in_aux_id_list.
  split; [intro H; destruct H as [_ H]; rewrite Nat.add_0_r in H; apply H |].
  intro H; split; [| rewrite <- Nat.add_0_r in H; apply H].
  apply Nat.le_0_l.
Qed.

Theorem fin_nat_to_sub_fin : forall (P : Ensemble nat),
    is_fin_nat_pred P -> is_sub_fin_pred P.
Proof.
  intros P fP. destruct fP as [n mPn].
  exists (id_list n). intros m Pm. rewrite in_id_list. apply mPn. apply Pm.
Qed.

Theorem fin_nat_to_fin : forall (P : Ensemble nat),
    Δ₁ P -> is_fin_nat_pred P -> is_fin_pred P.
Proof.
  intros P dP fP. apply dec_sub_fin. apply dP.
  unfold discrete. apply Nat.eq_decidable. apply fin_nat_to_sub_fin. apply fP.
Qed.

Fixpoint max_list (l : list nat) : nat :=
  match l with
  | nil => 0
  | cons n l' => Nat.max (S n) (max_list l')
  end.

Lemma in_le_max_list : forall (l : list nat) (n : nat),
    n ∈ₗ l -> n < max_list l.
Proof.
  intros l; induction l; intros n nl; [inversion nl |].
  destruct nl as [na | nl]; [subst|].
  - apply Nat.le_max_l.
  - specialize (IHl n nl). apply (Nat.le_trans _ _ _ IHl (Nat.le_max_r _ _)).
Qed.

Theorem sub_fin_to_fin_nat : forall (P : Ensemble nat),
    is_sub_fin_pred P -> is_fin_nat_pred P.
Proof.
  intros P fP. destruct fP as [l aPl].
  exists (max_list l). intros n Pn. apply (in_le_max_list l n (aPl n Pn)).
Qed.

Theorem fin_nat_sub_fin :
  forall (P : Ensemble nat), is_fin_nat_pred P <-> is_sub_fin_pred P.
Proof.
  exact (fun P => (conj (fin_nat_to_sub_fin P) (sub_fin_to_fin_nat P))).
Qed.

Theorem fin_nat_fin : forall (P : Ensemble nat),
    Δ₁ P -> is_fin_nat_pred P <-> is_fin_pred P.
Proof.
  intros P dP. rewrite fin_nat_sub_fin. apply dec_sub_fin. apply dP.
  unfold discrete. apply Nat.eq_decidable.
Qed.

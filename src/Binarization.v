From Stdlib Require Import Nat.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import List.
From Corelib.Program Require Import Wf Basics Tactics.

Lemma decomp_div_2 : forall n : nat,
    { m : nat | n = 2 * m } + { m : nat | n = 1 + 2 * m }.
Proof.
  intro n; induction n.
  - left. exists 0. reflexivity.
  - destruct IHn as [[m Hm]|[m Hm]].
    -- right. exists m. rewrite <- Hm. reflexivity.
    -- left. exists (S m). rewrite Hm. lia.
Defined.

Lemma uniq_decomp_even : forall n : nat, forall p k : { m : nat | n = 2 * m },
    p = k.
Proof.
  intros. apply eq_sig_hprop. intros.
  apply Peano_dec.UIP_nat. destruct p,k. simpl.
  rewrite e in e0. apply (Nat.mul_reg_l x x0 2).
  intro H; inversion H. apply e0.
Qed.

Lemma uniq_decomp_odd : forall n : nat, forall p k : { m : nat | n = 1 + 2 * m },
    p = k.
Proof.
  intros. apply eq_sig_hprop. intros.
  apply Peano_dec.UIP_nat. destruct p,k. simpl.
  rewrite e in e0.
  rewrite Nat.add_cancel_l in e0. apply (Nat.mul_reg_l x x0 2).
  intro H; inversion H. apply e0.
Qed.

Lemma uniq_decomp : forall n : nat, forall p k :
    {m : nat | n = 2 * m } + { m : nat | n = 1 + 2 * m }, p = k.
Proof.
  intros. destruct p,k; try f_equal.
  apply uniq_decomp_even. destruct s as [m e]. destruct s0 as [m' e'].
  exfalso. rewrite e in e'. apply (Nat.Even_Odd_False (2 * m)).
  exists m. reflexivity. rewrite e'.
  rewrite Nat.add_comm; exists m'; reflexivity.
  destruct s as [m e]. destruct s0 as [m' e'].
  exfalso. rewrite e in e'. apply (Nat.Even_Odd_False (2 * m')).
  exists m'; reflexivity.
  rewrite <- e'. exists m.
  rewrite Nat.add_comm; reflexivity.
  apply uniq_decomp_odd.
Qed.

Definition to_bin (n : nat) : bool :=
  match n with
  | 0 => false
  | S _ => true
  end.

Fixpoint nat_list_bool (n : nat) (k : nat) : list bool :=
  match k with
  | S k' => match decomp_div_2 n with
            | inl (exist _ m e) => false :: nat_list_bool m k'
            | inr (exist _ m e) => true :: nat_list_bool m k'
            end
  | 0 => nil
  end.

Lemma even_list_bool : forall (n k : nat),
    nat_list_bool (2 * n) (S k) = false :: nat_list_bool n k.
Proof.
  intros. unfold nat_list_bool.
  rewrite (uniq_decomp (2 * n) (decomp_div_2 (2 * n))
             (inl (exist _ n eq_refl))).
  reflexivity.
Qed.

Lemma odd_list_bool : forall (n k : nat),
    nat_list_bool (1 + 2 * n) (S k) = true :: nat_list_bool n k.
Proof.
  intros. unfold nat_list_bool.
  rewrite (uniq_decomp (1 + 2 * n) (decomp_div_2 (1 + 2 * n))
             (inr (exist _ n eq_refl))).
  reflexivity.
Qed.

Lemma length_nat_list : forall (n k : nat), length (nat_list_bool n k) = k.
Proof.
  intros n k; revert n; induction k; intro n; [reflexivity|].
  simpl.
  destruct (decomp_div_2 n) as [[m e] | [m e]]; simpl; rewrite IHk; reflexivity.
Qed.

Fixpoint list_bool_nat (l : list bool) : nat :=
  match l with
  | nil => 0
  | cons true l => 1 + 2 * (list_bool_nat l)
  | cons false l => 2 * (list_bool_nat l)
  end.

Theorem list_nat_list : forall (l : list bool),
    nat_list_bool (list_bool_nat l) (length l) = l.
Proof.
  intro l; induction l; [reflexivity| destruct a].
  - simpl length; unfold list_bool_nat. rewrite odd_list_bool.
    f_equal. apply IHl.
  - simpl length; unfold list_bool_nat. rewrite even_list_bool.
    f_equal. apply IHl.
Qed.

Lemma list_nat_size : forall (l : list bool),
    list_bool_nat l < 2 ^ (length l).
Proof.
  intro l; induction l; [exact Nat.lt_0_1|].
  case a.
  - unfold list_bool_nat. simpl length. unfold pow.
    specialize (Nat.mul_le_mono_l _ _ 2 IHl); intro ineq.
    unfold list_bool_nat, length in ineq.
    simpl. simpl in ineq.
    rewrite Nat.add_succ_r in ineq. apply ineq.
  - unfold list_bool_nat. simpl length. unfold pow.
    unfold list_bool_nat, length in IHl.
    apply Nat.add_lt_mono. apply IHl. rewrite Nat.add_0_r.
    rewrite Nat.add_0_r. apply IHl.
Qed.

Theorem nat_list_nat : forall (n k : nat),
    n < 2 ^ k -> list_bool_nat (nat_list_bool n k) = n.
Proof.
  intros n k nk. revert n nk; induction k; intros n nk.
  - simpl. simpl in nk. inversion nk. reflexivity. inversion H0.
  - destruct (decomp_div_2 n) as [[m mn]|[m mn]].
    + rewrite mn. rewrite even_list_bool. simpl. rewrite IHk.
      reflexivity. rewrite Nat.mul_lt_mono_pos_l. rewrite <- mn.
      apply nk. apply Nat.lt_0_2.
    + rewrite mn. rewrite odd_list_bool. simpl. rewrite IHk.
      reflexivity.
      rewrite mn in nk. simpl in nk.
      assert (S m <= 2 ^ k).
      rewrite (Nat.mul_le_mono_pos_l _ _ 2).
      simpl. rewrite (Nat.add_comm m).
      simpl. rewrite (Nat.add_0_r m); rewrite (Nat.add_0_r m) in nk.
      apply nk. apply Nat.lt_0_2. apply H.
Qed.

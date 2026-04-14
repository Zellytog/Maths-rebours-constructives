From Stdlib Require Import Sets.Ensembles.
From Stdlib Require Import List.
From Stdlib Require Import Logic.Decidable.

From ReverseMaths Require Import Decidable.

Notation "a ∈ P" := (Ensembles.In _ P a) (at level 80).
Notation "a ∈ₗ l" := (List.In a l) (at level 80).

Definition is_sub_fin_pred {A : Type} (P : Ensemble A) : Prop :=
  exists l : list A, forall a : A, a ∈ P -> a ∈ₗ l.

Definition is_fin_pred {A : Type} (P : Ensemble A) : Prop :=
  exists l : list A, forall a : A, a ∈ P <-> a ∈ₗ l.

Lemma fin_to_sub_fin : forall {A : Type} (P : Ensemble A),
    is_fin_pred P -> is_sub_fin_pred P.
Proof.
  intros A P fP; destruct fP as [l alP]. exists l; intros a Pa. apply alP.
  apply Pa.
Qed.

Definition list_to_set {A : Type} (l : list A) : Ensemble A :=
  fun a => a ∈ₗ l.

Theorem is_fin_list_pred : forall {A : Type} (l : list A),
    is_fin_pred (list_to_set l).
Proof.
  intros A l. exists l. intro a. unfold list_to_set, Ensembles.In; simpl.
  apply iff_refl.
Qed.

Theorem is_fin_union : forall {A : Type} (P P' : Ensemble A),
    is_fin_pred P -> is_fin_pred P' -> is_fin_pred (Union _ P P').
Proof.
  intros A P P' fP fP'. destruct fP as [l Pl]; destruct fP' as [l' Pl'].
  exists (l ++ l'). intro a. unfold Ensembles.In. rewrite in_app_iff. split.
  - intro aPP'. destruct aPP' as [a aP | a aP'].
    -- left. apply Pl. apply aP.
    -- right. apply Pl'. apply aP'.
  - intro H; destruct H as [al | al'].
    -- apply Union_introl. apply Pl. apply al.
    -- apply Union_intror. apply Pl'. apply al'.
Qed.

Theorem is_sub_fin_union : forall {A : Type} (P P' : Ensemble A),
    is_sub_fin_pred P -> is_sub_fin_pred P' -> is_sub_fin_pred (Union _ P P').
Proof.
  intros A P P' fP fP'. destruct fP as [l Pl]; destruct fP' as [l' Pl'].
  exists (l ++ l'). intro a. unfold Ensembles.In. rewrite in_app_iff.
  intro aPP'. destruct aPP' as [a aP | a aP'].
  - left. apply Pl. apply aP.
  - right. apply Pl'. apply aP'.
Qed.

Theorem is_sub_fin_inter : forall {A : Type} (P P' : Ensemble A),
    is_sub_fin_pred P -> is_sub_fin_pred P' -> is_sub_fin_pred (Intersection _ P P').
Proof.
  intros A P P' fP fP'. destruct fP as [l Pl]; destruct fP' as [l' Pl'].
  exists l. intro a. intro aPP'. destruct aPP' as [a aP aP'].
  apply Pl. apply aP.
Qed.

Fixpoint UnionPred {A : Type} (L : list (Ensemble A)) : Ensemble A :=
  match L with
  | nil => fun _ => False
  | P :: L' => Union A P (UnionPred L')
  end.

Lemma list_fin_union : forall {A : Type} (L : list (Ensemble A)),
    (forall P : Ensemble A, P ∈ₗ L -> is_fin_pred P) ->
    exists l : list (list A), forall a : A,
      a ∈ UnionPred L <-> exists l' : list A, l' ∈ₗ l /\ a ∈ₗ l'.
Proof.
  intros A L H. induction L as [ | P L IHL].
  - exists nil. unfold Ensembles.In. simpl. intro a. split.
    -- intro F; inversion F.
    -- intro H'; destruct H' as [_ [F _]]; apply F.
  - assert (forall P, P ∈ₗ L -> is_fin_pred P) as fL.
    intros Q QL. apply H. simpl. right; apply QL.
    specialize (IHL fL). destruct IHL as [l eqa].
    assert (is_fin_pred P). apply H. simpl. left; reflexivity.
    destruct H0 as [lP eqP]. exists (lP :: l).
    intro a; split; unfold Ensembles.In; simpl.
    -- intro aPL. destruct aPL as [a aP | a aL].
       ++ exists lP. split. left; reflexivity. rewrite <- eqP. apply aP.
       ++ apply eqa in aL. destruct aL as [l' [l'l al']].
          exists l'. split. right. apply l'l. apply al'.
    -- intro ex. destruct ex as [l' [[lPl' | l'l] al']]; subst.
       ++ apply Union_introl. rewrite eqP. apply al'.
       ++ apply Union_intror. rewrite eqa. exists l'. apply (conj l'l al').
Qed.

Lemma is_fin_Union : forall {A : Type} (L : list (Ensemble A)),
    (forall P : Ensemble A, P ∈ₗ L -> is_fin_pred P) ->
    is_fin_pred (UnionPred L).
Proof.
  intros A L H. specialize (list_fin_union L H); intro H0.
  destruct H0 as [llA Hl]. exists (flat_map (fun x => x) llA).
  intros a. rewrite Hl.
  specialize (in_flat_map (fun x => x) llA a); intro H0.
  symmetry in H0. simpl in H0. apply H0.
Qed.

Lemma dec_in_list : forall {A : Type}, discrete A ->
  forall (l : list A) (a : A), decidable (a ∈ₗ l).
Proof.
  intros A discA l; induction l; intros b.
  - right; intro bn. simpl in bn. apply bn.
  - destruct (IHl b) as [bl | nbl].
    + left. right. apply bl.
    + destruct (discA a b) as [ab | nab].
      ++ left. left. apply ab.
      ++ right. intro bal. destruct bal as [ab | bl]. apply (nab ab).
         apply (nbl bl).
Qed.

Lemma dec_sub_fin_to_fin : forall {A : Type} (P : Ensemble A),
    Δ₁ P -> discrete A -> is_sub_fin_pred P -> is_fin_pred P.
Proof.
  intros A P dP discA finP. destruct finP as [l subl].
  revert P dP subl; induction l; intros P dP subl.
  exists nil. intro a. split. apply subl. intro H; inversion H.
  specialize (IHl (fun x => P x /\ x <> a)).
  assert (is_fin_pred (fun x => P x /\ x <> a)). apply IHl.
  - intro b. unfold Ensembles.In; simpl. apply dec_and.
    apply dP. apply dec_not. apply discA.
  - intros b Hb. destruct Hb as [Pb nba].
    specialize (subl b Pb). inversion subl. exfalso. symmetry in H.
    apply (nba H). apply H.
  - destruct H as [l' eql]. destruct (dP a) as [Pa | nPa].
    + exists (a :: l'). intro b. destruct (discA a b) as [ab |nab].
      ++ rewrite <- ab. split; intro. simpl. left; reflexivity.
         apply Pa.
      ++ split.
      -- intro Pb. right. apply eql. split. apply Pb. intro; apply nab.
         symmetry; apply H.
      -- intro bal'. inversion bal'. exfalso. apply (nab H).
         assert (P b /\ b <> a). apply eql. apply H. destruct H0. apply H0.
    + exists l'. assert (forall b, P b <-> P b /\ b <> a).
      intros b; split. intro Pb. split. apply Pb. intro ba. rewrite <- ba in nPa.
      apply (nPa Pb). intro Pbba. destruct Pbba as [Pb _]; apply Pb.
      intro b. rewrite H. apply eql.
Qed.

Lemma dec_sub_fin : forall {A : Type} (P : Ensemble A),
    Δ₁ P -> discrete A -> is_sub_fin_pred P <-> is_fin_pred P.
Proof.
  intros A P dP diA; split;
    [exact (dec_sub_fin_to_fin P dP diA)| exact (fin_to_sub_fin P)].
Qed.

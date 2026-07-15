(* begin hide *)
From Stdlib Require Import List.
Import ListNotations.
From Stdlib Require Import Recdef.
From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import Sorted.
From Stdlib Require Import Permutation.

Print Term Sorted.
Print Term HdRel.

Check Sorted_cons.
Check Sorted_nil.
Check HdRel_nil.
Check HdRel_cons.

Set Warnings "-unused-pattern-matching-variable".
(* end hide *)

Definition len (p:list nat * list nat) := length (fst p) + length (snd p).

Function merge (p: list nat * list nat) {measure len p}:=
  match p with
  | ([], l2) => l2
  | (l1, []) => l1
  | (h1::l1, h2::l2) =>
      if h1 <=? h2
      then h1::(merge (l1,h2::l2))
      else h2::(merge (h1::l1,l2))
  end.
Proof.
  - intros p l1 l2 h1 l0 Hl1 h2 l3 Hl2 Hp Hcomp.
    unfold len.
    simpl.
    lia.
  - intros p l1 l2 h1 l0 Hl1 h2 l3 Hl2 Hp Hcomp.
    unfold len.
    simpl.
    lia.
Qed.

Definition le_all x l := forall y, In y l -> x <= y.

Lemma le_all_sorted: forall l x, Sorted le l -> le_all x l -> Sorted le (x :: l).
Proof.
  intros l x Hl Hx.
  destruct l as [| h t].
  - apply Sorted_cons.
    exact Hl.
    apply HdRel_nil.
  - apply Sorted_cons.
    exact Hl.
    apply HdRel_cons.
    apply Hx.
    left.
    reflexivity.
Qed.

Lemma sorted_le_all: forall l x, Sorted le (x :: l) -> le_all x l.
Proof.
  induction l as [| h t IH].
  - intros x H.
    unfold le_all.
    intros y Hy.
    inversion Hy.
  - intros x H.
    unfold le_all.
    intros y Hy.
    inversion H as [| ? ? H_sorted H_hd].
    subst.
    inversion H_hd as [| ? ? H_le].
    subst.
    destruct Hy as [Eq | In_t].
    + subst.
      exact H_le.
    + assert (le_all h t) as H_all_t.
      * apply IH.
        exact H_sorted.
      * unfold le_all in H_all_t.
        assert (h <= y) as H_h_y.
        -- apply H_all_t.
           exact In_t.
        -- lia.
Qed.

Lemma merge_permuta: forall (l1 l2: list nat), Permutation (l1 ++ l2) (merge(l1,l2)).
Proof.
  enough (forall p : list nat * list nat, Permutation (fst p ++ snd p) (merge p)) as H.
  - intros l1 l2.
    exact (H (l1, l2)).
  - intro p.
    functional induction (merge p).
    + simpl.
      apply Permutation_refl.
    + simpl.
      rewrite app_nil_r.
      apply Permutation_refl.
    + simpl in *.
      apply perm_skip.
      exact IHl.
    + simpl in *.
      eapply Permutation_trans.
      * exact (Permutation_sym (Permutation_middle (h1::l1) l2 h2)).
      * apply perm_skip.
        exact IHl.
Qed.

Lemma merge_correto: forall l1 l2, Sorted le l1 -> Sorted le l2 -> Sorted le (merge (l1,l2)).
Proof.
  enough (forall p : list nat * list nat, Sorted le (fst p) -> Sorted le (snd p) -> Sorted le (merge p)) as H.
  - intros l1 l2.
    exact (H (l1, l2)).
  - intro p.
    functional induction (merge p).
    + simpl.
      intros H1 H2.
      exact H2.
    + simpl.
      intros H1 H2.
      exact H1.
    + simpl.
      intros H1 H2.
      apply le_all_sorted.
      * simpl in IHl.
        apply IHl.
        -- inversion H1.
           auto.
        -- exact H2.
      * intros y Hy.
        apply Nat.leb_le in e0.
        assert (In y (l1 ++ h2 :: l2)) as HIn.
        -- eapply Permutation_in.
           ++ apply Permutation_sym.
              exact (merge_permuta l1 (h2 :: l2)).
           ++ exact Hy.
        -- apply in_app_or in HIn as [HIn | HIn].
           ++ apply (sorted_le_all l1 h1 H1).
              exact HIn.
           ++ simpl in HIn.
              destruct HIn as [Eq | HIn].
              ** subst.
                 exact e0.
              ** apply Nat.le_trans with h2.
                 --- exact e0.
                 --- apply (sorted_le_all l2 h2 H2).
                     exact HIn.
    + simpl.
      intros H1 H2.
      apply le_all_sorted.
      * simpl in IHl.
        apply IHl.
        -- exact H1.
        -- inversion H2.
           auto.
      * intros y Hy.
        apply Nat.leb_nle in e0.
        assert (h2 <= h1) by lia.
        assert (In y ((h1 :: l1) ++ l2)) as HIn.
        -- eapply Permutation_in.
           ++ apply Permutation_sym.
              exact (merge_permuta (h1 :: l1) l2).
           ++ exact Hy.
        -- simpl in HIn.
           destruct HIn as [Eq | HIn].
           ++ subst.
              lia.
           ++ apply in_app_or in HIn as [HIn | HIn].
              ** apply Nat.le_trans with h1.
                 --- lia.
                 --- apply (sorted_le_all l1 h1 H1).
                     exact HIn.
              ** apply (sorted_le_all l2 h2 H2).
                 exact HIn.
Qed.

Function mergesort (l: list nat) {measure length l} :=
  match l with
  | [] => []
  | [h] => [h]
  | h1::h2::l' =>

      let l1_half := Nat.div2 (length l) in
      let l1 := firstn l1_half l in
      let l2 := skipn l1_half l in
      merge(mergesort l1 , mergesort l2)
  end.
Proof.
  - intros.
    rewrite length_skipn.
    apply Nat.sub_lt.
    + apply Nat.le_div2_diag_l.
    + simpl.
      apply Nat.lt_0_succ.
  - intros.
    rewrite length_firstn.
    apply Nat.le_lt_trans with (Nat.div2 (length (h1 :: h2 :: l'))).
    + lia.
    + apply Nat.lt_div2.
      simpl.
      lia.
Qed.

Theorem mergesort_correto: forall l, Sorted le (mergesort l) /\ Permutation l (mergesort l).
Proof.
  intro l.
  functional induction (mergesort l).
  - split.
    + constructor.
    + constructor.
  - split.
    + constructor.
      * constructor.
      * constructor.
    + apply Permutation_refl.
  - destruct IHl0 as [IHs0 IHp0].
    destruct IHl1 as [IHs1 IHp1].
    split.
    + apply merge_correto.
      * exact IHs0.
      * exact IHs1.
    + apply Permutation_trans with (firstn (Nat.div2 (length (h1::h2::l'))) (h1::h2::l') ++ skipn (Nat.div2 (length (h1::h2::l'))) (h1::h2::l')).
      * rewrite firstn_skipn.
        apply Permutation_refl.
      * apply Permutation_trans with (mergesort (firstn (Nat.div2 (length (h1::h2::l'))) (h1::h2::l')) ++ mergesort (skipn (Nat.div2 (length (h1::h2::l'))) (h1::h2::l'))).
        -- apply Permutation_app.
           ++ exact IHp0.
           ++ exact IHp1.
        -- apply merge_permuta.
Qed.

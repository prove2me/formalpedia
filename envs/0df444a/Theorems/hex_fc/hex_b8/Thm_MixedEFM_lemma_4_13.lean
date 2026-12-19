-- Prove2me | Theorems.hex_fc.hex_b8.Thm_MixedEFM_lemma_4_13
-- name    : MixedEFM.lemma_4_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-18T17:01:59.149775+00:00
-- url     : https://prove2.me/theorems/fcb88585-2199-5cbc-8292-054d8d40826a
-- title:
--   Lemma 4.13 (corrected: chore-maximality relative to final $\widehat Z$)
-- statement:
--   In Case II.2, every Algorithm 6 execution with nonempty final chore set returns a partition into meta-goods, subjective goods, and $1\le k<n$ objective chores. Interest sets are pairwise disjoint; each meta-good is good-minimal and chore-maximal relative to the final chores; every final chore together with every sub-collection of the returned goods and meta-goods is strictly negative for every agent. Algorithm 6 is polynomial time.
--
--   Differences from the source:
--   - correction: chore-maximality against all objective chores outside each meta-good → chore-maximality against the final updated chore set Ẑ; reason: the printed form is false on the Lemma 4.5 instance (u_1=(10,-100,-1,-20), u_2=(-100,10,-1,-20): Ẑ={c_2}, M_1={g_1}, u_1(M_1∪{c_1})=9); (P3) with S={M_j} proves the repaired form.
--   - encoding: Algorithm 6 runs in polynomial time → a total CookPvsNP.PolyTimeComputable function on canonical binary codes of the instance and the Algorithm 2 state whose value encodes an Algorithm 6 output; reason: explicit machine model and coding.
-- source:
--   arXiv:2511.04891v2, Lemma 4.13, p. 25; corrected using (P3) and Algorithm 6, pp. 24-25

import Definitions.hex_26.hex_f8.Def_MixedEFM_Algorithm2Output

namespace MixedEFM

/-- Lemma 4.13, with (P2)'s chore-maximality corrected to the final remaining chore set
(arXiv:2511.04891v2, pp.24--25). -/
theorem lemma_4_13 :
    (∀ {Agent Item : Type} [Fintype Agent] [Nonempty Agent] [DecidableEq Agent]
      [Fintype Item] [DecidableEq Item] (I : Model Agent Item)
      (input : BundleState Item) (out : RefineState Item),
      Algorithm2Output I input → 1 ≤ input.chores.card →
      input.chores.card < Fintype.card Agent → Algorithm6Output I input out →
      out.chores.Nonempty →
      blocksDisjoint out.blocks ∧ Disjoint (out.blocks.biUnion id) out.looseGoods ∧
      Disjoint (out.blocks.biUnion id ∪ out.looseGoods) out.chores ∧
      covers out.blocks (out.looseGoods ∪ out.chores) ∧
      (∀ g ∈ out.looseGoods, I.IsSubjectiveGood g) ∧
      (∀ c ∈ out.chores, I.IsObjectiveChore c) ∧
      1 ≤ out.chores.card ∧ out.chores.card < Fintype.card Agent ∧
      (∀ S ∈ out.blocks, ∀ T ∈ out.blocks, S ≠ T →
        Disjoint (Bundles.InterestSet I S) (Bundles.InterestSet I T)) ∧
      (∀ S ∈ out.blocks,
        Bundles.GoodMinimal I S ∧ Bundles.ChoreMaximalWithin I S out.chores) ∧
      (∀ c ∈ out.chores, ∀ i, ∀ Xs ⊆ out.looseGoods, ∀ Bs ⊆ out.blocks,
        I.utility i (insert c (subUnion Xs Bs)) < 0)) ∧
    ∃ f : List Bool → List Bool, CookPvsNP.PolyTimeComputable f ∧
      ∀ I : RatInstance, ∀ input : BundleState (Fin I.m),
      1 ≤ input.chores.card → input.chores.card < I.n →
      ∃ out : RefineState (Fin I.m),
        f (I.code ++ bundleStateCode input) = refineStateCode out ∧
        (Algorithm2Output I.toModel input → Algorithm6Output I.toModel input out) := by sorry

end MixedEFM

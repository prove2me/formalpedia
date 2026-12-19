-- Prove2me | Theorems.hex_fe.hex_10.Thm_MixedEFM_lemma_4_6
-- name    : MixedEFM.lemma_4_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:05:29.684657+00:00
-- url     : https://prove2.me/theorems/fe10d5e9-0da9-5f23-bc8a-1861f77a14ce
-- title:
--   Lemma 4.6 — integral flows encode exactly the extendable candidate rounds
-- statement:
--   Integral value-$q_t$ flows satisfying Figure 1's unit capacities and the $b_t$ capacity correspond in both directions to candidate rounds satisfying $q_t-p\le b_t$, up to unnamed dummies, and flow profit equals matching value.
--
--   Differences from the source:
--   - encoding: a network flow on the displayed graph → its integral unit paths indexed by recipients, with every displayed capacity stated; reason: equivalent finite encoding that forgets only dummy identities.
-- source:
--   arXiv:2511.04891v2, Lemma 4.6, p. 17

import Definitions.hex_78.hex_a5.Def_MixedEFM_Algorithm4Execution

namespace MixedEFM

/-- Lemma 4.6 (arXiv:2511.04891v2, p.17): integral value-`q` flows and extendable
candidate rounds correspond in both directions, with identical profit/value. -/
theorem lemma_4_6 {Agent Item : Type} [Fintype Agent] [Nonempty Agent]
    [DecidableEq Agent] [Fintype Item] [DecidableEq Item]
    (I : Model Agent Item) (Z : Finset Item) (B : Finset (Finset Item)) (q b : ℕ) :
    (∀ F : RoundFlow Agent Item, F.Feasible Z B q b →
      ∃ R : CandidateRound Agent Item,
        R.Valid Z B q b ∧ F.Encodes R ∧ F.profit I = R.value I) ∧
    (∀ R : CandidateRound Agent Item, R.Valid Z B q b →
      ∃ F : RoundFlow Agent Item,
        F.Feasible Z B q b ∧ F.Encodes R ∧ F.profit I = R.value I) := by sorry

end MixedEFM

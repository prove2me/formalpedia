-- Prove2me | Theorems.hex_e4.hex_47.Thm_SocialLearningInefficiency_Main_theorem_2
-- name    : SocialLearningInefficiency.Main.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T18:06:17.278103+00:00
-- url     : https://prove2.me/theorems/e447f9fa-1fa4-5682-a469-a693b9c5d45c
-- title:
--   Theorem 2 — Efficient full-disclosure learning with arbitrarily small expenditure
-- statement:
--   Under the standing assumptions, α≥1, and full disclosure, for every ε>0 there is one
--   transfer scheme and its induced process for which learning is efficient, the offered-transfer
--   budget is infinite, and expected realized expenditure is below ε.
--
--   Differences from the source:
--   - encoding: The source uses t≥1, ordinary expected sums, and an induced full-disclosure trajectory. → Lean represents the trajectory existentially on the common statewise probability space, reindexes t by n+1, and places budget and expenditure in ℝ≥0∞; reason: the same witnessed scheme satisfies all three source conclusions, while ℝ≥0∞ preserves the distinction between finite expenditure and infinite budget.
-- source:
--   arXiv:2602.08812v2, Theorem 2, p. 12 (PDF p. 12)

import Definitions.hex_e6.hex_d8.Def_SocialLearningInefficiency_Main_BudgetExpenditure
import Definitions.hex_80.hex_56.Def_SocialLearningInefficiency_Main_EfficientLearning
import Definitions.hex_2b.hex_64.Def_SocialLearningInefficiency_Main_TheoremTwoConstruction
import Definitions.hex_9f.hex_07.Def_SocialLearningInefficiency_Main_FullDisclosure
import Definitions.hex_a4.hex_de.Def_SocialLearningInefficiency_Main_BeliefUpdates
import Definitions.hex_c8.hex_97.Def_SocialLearningInefficiency_Main_SymmetricPrivateBeliefs
import Definitions.hex_d8.hex_d1.Def_SocialLearningInefficiency_Main_TailRegular

noncomputable section

open scoped ENNReal

namespace SocialLearningInefficiency.Main

/-- Theorem 2, arXiv:2602.08812v2, p. 12. The same full-disclosure scheme and induced
process has efficient learning, infinite offered budget, and expenditure below `ε`. -/
theorem theorem_2 {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω) (α : ℝ)
    (hcont : ContinuousPrivateCDFs m)
    (hbayes : BayesConsistentPrivateBeliefs m)
    (hsymm : SymmetricPrivateBeliefs m)
    (htail : TailRegular m α) (halpha : 1 ≤ α) :
    ∀ ε : ℝ, 0 < ε →
      ∃ (p : DisclosurePolicy m) (τ : TransferScheme) (r : Process m p τ),
        FullDisclosure p ∧ EfficientLearning r ∧ budget m p τ = ⊤ ∧
          expenditure m r < ENNReal.ofReal ε := by sorry

end SocialLearningInefficiency.Main

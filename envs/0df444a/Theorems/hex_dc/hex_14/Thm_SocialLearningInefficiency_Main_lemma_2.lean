-- Prove2me | Theorems.hex_dc.hex_14.Thm_SocialLearningInefficiency_Main_lemma_2
-- name    : SocialLearningInefficiency.Main.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T18:06:17.458668+00:00
-- url     : https://prove2.me/theorems/dc14a39c-cc1d-546e-bd75-92d6765e049e
-- title:
--   Lemma 2 — Expected capped log-likelihood update
-- statement:
--   If α≥1, then for every transfer cap barτ in [0,1) there is a finite nonnegative constant M,
--   uniform over every disclosure policy, transfer scheme, process, and time, such that the
--   expected indicator of |τ_n(ν_n)|≤barτ times the absolute planner log-odds increment is at
--   most M times the pre-private-signal mistake probability.
--
--   Differences from the source:
--   - encoding: Source time is t=1,2,... and uses an ordinary expectation. → Lean time n represents t=n+1 and the nonnegative expectation is a lintegral in ℝ≥0∞; reason: the encoding preserves the indicator, absolute increment, constant uniformity, and inequality while avoiding nonintegrable-integral fallback behavior.
-- source:
--   arXiv:2602.08812v2, Lemma 2, p. 16 (PDF p. 16)

import Definitions.hex_80.hex_56.Def_SocialLearningInefficiency_Main_EfficientLearning
import Definitions.hex_a4.hex_de.Def_SocialLearningInefficiency_Main_BeliefUpdates
import Definitions.hex_c8.hex_97.Def_SocialLearningInefficiency_Main_SymmetricPrivateBeliefs
import Definitions.hex_d8.hex_d1.Def_SocialLearningInefficiency_Main_TailRegular

noncomputable section

open scoped ENNReal

namespace SocialLearningInefficiency.Main

/-- Lemma 2, arXiv:2602.08812v2, p. 16. The indicator restricting the realized offer
and the uniformity of `M` over every policy, scheme, and time are explicit. -/
theorem lemma_2 {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω) (α : ℝ)
    (hcont : ContinuousPrivateCDFs m)
    (hbayes : BayesConsistentPrivateBeliefs m)
    (hsymm : SymmetricPrivateBeliefs m)
    (htail : TailRegular m α) (halpha : 1 ≤ α) :
    ∀ barτ : ℝ, 0 ≤ barτ → barτ < 1 →
      ∃ M : ℝ, 0 ≤ M ∧
        ∀ (p : DisclosurePolicy m) (τ : TransferScheme) (r : Process m p τ) (n : ℕ),
          cappedExpectedLogIncrement m p τ barτ n ≤
            ENNReal.ofReal M * preSignalMistakeProbability m p τ n := by sorry

end SocialLearningInefficiency.Main

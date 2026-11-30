-- Prove2me | Theorems.hex_e7.hex_0c.Thm_PI_OrbJet_OJ_norm_coeff_prod_le
-- name    : PI.OrbJet.OJ.norm_coeff_prod_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:24:36.170059+00:00
-- url     : https://prove2.me/theorems/e70c7962-541a-569c-a247-48f330c60e6b
-- title:
--   OJ: norm coeff prod le
-- statement:
--   The OJ construction uses the norm coeff prod le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetMul.lean#L88-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetMul.lean#L88-L101

import Definitions.hex_da.hex_a6.Def_Formalism_PeriodIntegrals_OrbJetBase
import Definitions.hex_f7.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.OrbJet PI.OrbJet.OJ
variable {σ K : Type*} [NormedCommRing K] [IsUltrametricDist K]

theorem PI.OrbJet.OJ.norm_coeff_prod_le [NormOneClass K] {ι : Type*} (s : Finset ι) {A : ι → MvPolynomial σ K}
    {a : ι → ℝ} (ha0 : ∀ i ∈ s, 0 ≤ a i) (hA : ∀ i ∈ s, ∀ m, ‖MvPolynomial.coeff m (A i)‖ ≤ a i)
    (m : σ →₀ ℕ) : ‖MvPolynomial.coeff m (∏ i ∈ s, A i)‖ ≤ ∏ i ∈ s, a i := by sorry

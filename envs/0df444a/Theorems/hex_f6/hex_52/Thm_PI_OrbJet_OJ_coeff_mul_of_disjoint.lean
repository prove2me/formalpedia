-- Prove2me | Theorems.hex_f6.hex_52.Thm_PI_OrbJet_OJ_coeff_mul_of_disjoint
-- name    : PI.OrbJet.OJ.coeff_mul_of_disjoint
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:35.755204+00:00
-- url     : https://prove2.me/theorems/f6521d1e-a269-596a-bfaa-fefa68888b60
-- title:
--   OJ: coeff mul of disjoint
-- statement:
--   The OJ construction uses the coeff mul of disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetMul.lean#L49-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetMul.lean#L49-L73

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
variable {σ K : Type*} [CommSemiring K]

theorem PI.OrbJet.OJ.coeff_mul_of_disjoint {S1 S2 : Set σ} (hS : Disjoint S1 S2) {T1 T2 : MvPowerSeries σ K}
    (h1 : SerIn S1 T1) (h2 : SerIn S2 T2) {a b : σ →₀ ℕ} (ha : ∀ v, a v ≠ 0 → v ∈ S1)
    (hb : ∀ v, b v ≠ 0 → v ∈ S2) :
    MvPowerSeries.coeff (a + b) (T1 * T2) = MvPowerSeries.coeff a T1 * MvPowerSeries.coeff b T2 := by sorry

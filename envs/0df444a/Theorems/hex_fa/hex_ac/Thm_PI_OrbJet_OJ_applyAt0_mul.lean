-- Prove2me | Theorems.hex_fa.hex_ac.Thm_PI_OrbJet_OJ_applyAt0_mul
-- name    : PI.OrbJet.OJ.applyAt0_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:33.451433+00:00
-- url     : https://prove2.me/theorems/faacccde-125a-5f13-8871-941d056e55b4
-- title:
--   OJ: apply At0 mul
-- statement:
--   The OJ construction uses the apply At0 mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetMul.lean#L190-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetMul.lean#L190-L214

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
variable {Lt : Type} [Fintype Lt] [DecidableEq Lt] {N0 N1 : ℕ} (l : ℕ) [Fact l.Prime]

theorem PI.OrbJet.OJ.applyAt0_mul {A1 A2 : Set Lt} (hA : Disjoint A1 A2) {T1 T2 : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]}
    (h1 : SerIn {v | v.1 ∈ A1} T1) (h2 : SerIn {v | v.1 ∈ A2} T2) {P1 P2 : MvPolynomial (XZ Lt N0 N1) ℤ}
    (hP1 : P1 ∈ MvPolynomial.supported ℤ (xzLetter ⁻¹' A1)) (hP2 : P2 ∈ MvPolynomial.supported ℤ (xzLetter ⁻¹' A2)) :
    applyAt0 N0 N1 l (T1 * T2) (P1 * P2) = applyAt0 N0 N1 l T1 P1 * applyAt0 N0 N1 l T2 P2 := by sorry

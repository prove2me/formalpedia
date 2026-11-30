-- Prove2me | Theorems.hex_f8.hex_f3.Thm_GlobalTheory_CMCurveTest_isLieNormSq_scaleVec
-- name    : GlobalTheory.CMCurveTest.isLieNormSq_scaleVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:08:04.729353+00:00
-- url     : https://prove2.me/theorems/f8f3d58b-79a1-4a20-903b-7412f8c1155c
-- title:
--   CMCurve Test: is Lie Norm Sq scale Vec
-- statement:
--   The CMCurve Test construction uses the is Lie Norm Sq scale Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/PrimeSpectrumDualEq.lean#L114-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/PrimeSpectrumDualEq.lean#L114-L122

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_15.hex_ba.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_PrimeSpectrumDualEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped UpperHalfPlane
open GlobalTheory GlobalTheory.CMCurveTest
variable {R : Type} [CommRing R]

theorem GlobalTheory.CMCurveTest.isLieNormSq_scaleVec {P : Out.PolAV (Sp R)} {v : epsR R ⟶ P.A} {s : R →+* ℂ} {r : ℝ}
    (h : IsLieNormSq P v s r) (c : R) : IsLieNormSq P (scaleVec c v) s (‖s c‖ ^ 2 * r) := by sorry

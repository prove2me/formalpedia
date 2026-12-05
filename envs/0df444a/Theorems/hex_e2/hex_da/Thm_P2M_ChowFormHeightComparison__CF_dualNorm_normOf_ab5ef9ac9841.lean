-- Prove2me | Theorems.hex_e2.hex_da.Thm_P2M_ChowFormHeightComparison__CF_dualNorm_normOf_ab5ef9ac9841
-- name    : P2M_ChowFormHeightComparison__CF_dualNorm_normOf_ab5ef9ac9841
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:07:07.223307+00:00
-- url     : https://prove2.me/theorems/e2daf971-38f9-56f4-ba15-df564971f79c
-- title:
--   P2 M Chow Form Height Comparison  CF dual Norm norm Of ab5ef9ac9841: P2 M Chow Form Height Comparison  CF dual Norm norm Of ab5ef9ac9841
-- statement:
--   The P2 M Chow Form Height Comparison  CF dual Norm norm Of ab5ef9ac9841 construction uses the P2 M Chow Form Height Comparison  CF dual Norm norm Of ab5ef9ac9841 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SumNormSqUnitary.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SumNormSqUnitary.lean#L29-L34

import Mathlib
import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_fe.hex_9d.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfKnownTheorem
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_fa.hex_b6.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SumNormSqUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CxPts
open GroundTheory.Heights₂.Heights (HermNorm ArchData)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF

theorem P2M_ChowFormHeightComparison__CF_dualNorm_normOf_ab5ef9ac9841 {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (h : M.det ≠ 0) (y : Fin m → ℂ) :
    (normOf M h).dualNorm y = √(∑ a, ‖∑ k, M k a * y k‖ ^ 2) := by sorry

alias «ChowFormHeightComparison₂».«CF».«dualNorm_normOf» := P2M_ChowFormHeightComparison__CF_dualNorm_normOf_ab5ef9ac9841

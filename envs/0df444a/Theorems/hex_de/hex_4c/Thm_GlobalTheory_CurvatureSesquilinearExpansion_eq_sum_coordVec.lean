-- Prove2me | Theorems.hex_de.hex_4c.Thm_GlobalTheory_CurvatureSesquilinearExpansion_eq_sum_coordVec
-- name    : GlobalTheory.CurvatureSesquilinearExpansion.eq_sum_coordVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:57:46.72277+00:00
-- url     : https://prove2.me/theorems/de4c6dcc-5908-5877-89e7-fc8f106ad6ee
-- title:
--   Curvature Sesquilinear Expansion: eq sum coord Vec
-- statement:
--   The Curvature Sesquilinear Expansion construction uses the eq sum coord Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvPolyPullback.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvPolyPullback.lean#L13-L15

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_c7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvPolyPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial ComplexConjugate
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.GoodMetric
open GlobalTheory GlobalTheory.CurvatureSesquilinearExpansion

theorem GlobalTheory.CurvatureSesquilinearExpansion.eq_sum_coordVec {n : ℕ} (v : V n) : v = ∑ a, v.ofLp a • coordVec a := by sorry

-- Prove2me | Theorems.hex_f2.hex_52.Thm_P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_exists_poly_of_not_mem_430eeba38b88
-- name    : P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_exists_poly_of_not_mem_430eeba38b88
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:42:27.589674+00:00
-- url     : https://prove2.me/theorems/f252eb02-0b0d-542f-b5d1-5c63f9e6a71e
-- title:
--   P2 M Ground Theory Heights  Heights Pts Segre Chart Fibre Sum exists poly of not mem 430eeba38b88: P2 M Ground Theory Heights  Heights Pts Segre Chart Fibre Sum exists poly of not mem 430eeba38b88
-- statement:
--   The P2 M Ground Theory Heights  Heights Pts Segre Chart Fibre Sum exists poly of not mem 430eeba38b88 construction uses the P2 M Ground Theory Heights  Heights Pts Segre Chart Fibre Sum exists poly of not mem 430eeba38b88 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsSegreChartFibreSum.lean#L42-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsSegreChartFibreSum.lean#L42-L79

import Mathlib
import Definitions.hex_b9.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsSegreChartFibreSum
import Definitions.hex_40.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartZeroSet
import Definitions.hex_51.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartProjFinite
import Definitions.hex_e9.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartDim
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_17.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFibreBound
import Definitions.hex_5b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Assembly
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_71.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsSegreChartFibreSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsSmoothHerm IsArithVar IsGoodProj IsMultiHomogIdeal IsMultiHomog
  IsSheet IsSectionOn sheetDensity pot segre mcPts bsmul logNorm)
open ComplexSets
open GroundTheory.Heights₂.Heights.PtsSegreChartFibreSum
variable {n d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_exists_poly_of_not_mem_430eeba38b88 {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    (hJ : J.IsPrime) (hA : IsFiniteProjection J A) {f : MvPolynomial (Fin n) ℂ} (hf : f ∉ J) :
    ∃ q : MvPolynomial (Fin d) ℂ, q ≠ 0 ∧
      ∀ x ∈ zeroSet J, MvPolynomial.eval x f = 0 → MvPolynomial.eval (A *ᵥ x) q = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«PtsSegreChartFibreSum».«exists_poly_of_not_mem» := P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_exists_poly_of_not_mem_430eeba38b88

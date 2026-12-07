-- Prove2me | Theorems.hex_e0.hex_0d.Thm_GlobalTheory_AdjFlag_mid_eq
-- name    : GlobalTheory.AdjFlag.mid_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T18:46:07.208697+00:00
-- url     : https://prove2.me/theorems/e00d226f-f99b-5007-bda0-289ecb258f0e
-- title:
--   Adj Flag: mid eq
-- statement:
--   The Adj Flag construction uses the mid eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFlagCh2EqOfAdjacent.lean#L364-L429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFlagCh2EqOfAdjacent.lean#L364-L429

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_d4.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentRefl
import Definitions.hex_7c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricCombUnitOne
import Definitions.hex_9a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqSucc
import Definitions.hex_1b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointsOffOpenFinite
import Definitions.hex_ab.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMeasureDensityExistsStatement
import Definitions.hex_8d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernDensDetWeightEqNegLeviLogStatement
import Definitions.hex_0c.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityInequalityLogOneSubCosSqStatement
import Definitions.hex_cf.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePairExtensionCosSqBoundStatement
import Definitions.hex_7b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousCosSqAngleFunctionStatement
import Definitions.hex_e8.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientMetricNormProductFormulaStatement
import Definitions.hex_cf.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatSecDetDualTensorSupportStatement
import Definitions.hex_b5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricRestrictionVanishingLocusStatement
import Definitions.hex_24.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsoOfEqualSublinesShortExactStatement
import Definitions.hex_48.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricShortExactIsometricStatement
import Definitions.hex_9d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricIsometricOfIsometryStatement
import Definitions.hex_21.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricShortExactIsoIsometricStatement
import Definitions.hex_c2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsShortExactOfCompositionStatement
import Definitions.hex_f2.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactCompositionCompatibilityStatement
import Definitions.hex_f0.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactCompositionMetricCompatStatement
import Definitions.hex_52.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagCh2EqOfAdjacent
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
open GlobalTheory GlobalTheory.AdjFlag
open GlobalTheory.ArInt
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ}
open VMetric
variable {E : X.Modules} {r : ℕ} {h : VMetric p E r} (H : h.IsCInf) {fl fl' : Vert.Flag E r}

theorem GlobalTheory.AdjFlag.mid_eq [IsIntegral X] (hC : Published.ArCalc) (hX : IsRegSurf p) {n : ℕ} (hn : n + 1 < r)
    (h₀ : fl.SameStep fl' (Fin.castSucc ⟨n, by omega⟩)) (h₂ : fl.SameStep fl' (Fin.succ ⟨n + 1, hn⟩))
    {x y x' y' : ℝ} (hx : (grLB fl ⟨n, by omega⟩ H).IsSelfInter x)
    (hy : (grLB fl ⟨n + 1, hn⟩ H).IsSelfInter y) (hx' : (grLB fl' ⟨n, by omega⟩ H).IsSelfInter x')
    (hy' : (grLB fl' ⟨n + 1, hn⟩ H).IsSelfInter y') :
    x + y - (stepBc h fl ⟨n, by omega⟩ + stepBc h fl ⟨n + 1, hn⟩) =
      x' + y' - (stepBc h fl' ⟨n, by omega⟩ + stepBc h fl' ⟨n + 1, hn⟩) := by sorry

-- Prove2me | Theorems.hex_fe.hex_33.Thm_GlobalTheory_TrueGeo_ModelMetric_h_mPow_conj
-- name    : GlobalTheory.TrueGeo.ModelMetric.h_mPow_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T06:34:16.100245+00:00
-- url     : https://prove2.me/theorems/fe33a488-a178-5002-8f01-a147f9ba69c6
-- title:
--   Model Metric: h m Pow conj
-- statement:
--   The Model Metric construction uses the h m Pow conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MetricConjugationInvariant.lean#L135-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MetricConjugationInvariant.lean#L135-L172

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_40.hex_b3.Def_Development_AbelianVarietyTheory_Statements_HeightBoundStatement_HTBoundSt
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_86.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AltSumMultilinear
import Definitions.hex_d0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArakelovTopUnique
import Definitions.hex_3a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullbackStatement
import Definitions.hex_24.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPowStatement
import Definitions.hex_38.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleModelsOfHtBound
import Definitions.hex_5c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelOfLocMax
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisorStatement
import Definitions.hex_46.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FamilyMetricsSmoothStatement
import Definitions.hex_ef.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetryStatement
import Definitions.hex_36.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSmoothFunctionCInfAt
import Definitions.hex_86.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericallySmoothModel
import Definitions.hex_36.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationInvariant
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_bf.hex_7c.Thm_GlobalTheory_ProjVar_Var_Met_SmoothOn_mPow
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueCx
open GlobalTheory.CxPts TopologicalSpace
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.ModelMetric
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.TrueGeo.ModelMetric.h_mPow_conj {Δ : Y.Dv} {τ τ' : F →+* ℂ} (μ : Var.Met Y τ Δ) (μ' : Var.Met Y τ' Δ)
    {z : Pts Y τ} {z' : Pts Y τ'} (hb : Var.base z' = Var.base z) (hpos : z ∈ μ.posSet)
    (H : ∀ a, z ∈ Var.eqnSet τ Δ a → μ'.h a z' = μ.h a z) (k : ℕ) {b : Y.Fnˣ}
    (hbz : z ∈ Var.eqnSet τ (k • Δ) b) :
    (Var.mPow Y τ' Δ k μ').h b z' = (Var.mPow Y τ Δ k μ).h b z := by sorry

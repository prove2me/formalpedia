-- Prove2me | Theorems.hex_f3.hex_0f.Thm_GlobalTheory_ThetaDoubling_ex_dbl
-- name    : GlobalTheory.ThetaDoubling.ex_dbl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:32:02.192734+00:00
-- url     : https://prove2.me/theorems/f30fe70d-0bd3-5f61-8ed0-dfba27367f60
-- title:
--   Theta Doubling: ex dbl
-- statement:
--   The Theta Doubling construction uses the ex dbl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTateMetricPeriodFormula.lean#L21-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTateMetricPeriodFormula.lean#L21-L35

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_34.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTateMetricPeriodFormula
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_de.hex_1a.Thm_GlobalTheory_ThetaRR_dbl_comp
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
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
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
open GlobalTheory.Points (PtsOver)
open MonObj
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaDoubling
variable {k : Type} [CommRing k] {S : Scheme.{0}} {p : S ⟶ Sp k}

theorem GlobalTheory.ThetaDoubling.ex_dbl (P : PPAS S) {h : VMetric p (omega P.A) P.g} {σ : k →+* ℂ} {c : AlgChart p σ 1}
    {τ : V 1 → Matrix (Fin P.g) (Fin P.g) ℂ} {ex : Pt (V 1) P.g → CxPts (P.A.hom ≫ p) σ}
    (hc : IsPeriodChart h c τ ex) {v : V 1} (hv : v ∈ c.e.target) (z : Fin P.g → ℂ) :
    ex (GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.mulN 2 (v, z)) = PtsOver.map (dbl P) (dbl_comp P p) _ (ex (v, z)) := by sorry

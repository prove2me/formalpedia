-- Prove2me | Theorems.hex_fa.hex_3b.Thm_GlobalTheory_RelCotAb_ev_divMap_pairPt_periodChart
-- name    : GlobalTheory.RelCotAb.ev_divMap_pairPt_periodChart
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:27:50.200016+00:00
-- url     : https://prove2.me/theorems/fa3b5482-b66e-5776-bd64-b1474baea2de
-- title:
--   Rel Cot Ab: ev div Map pair Pt period Chart
-- statement:
--   The Rel Cot Ab construction uses the ev div Map pair Pt period Chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodChartTranslationLift.lean#L19-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodChartTranslationLift.lean#L19-L37

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_9b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactUnitPair
import Definitions.hex_1e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartTranslationLift
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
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
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (IsRegVar hermMat eval₂ bas relCot dRel IsRelAcyclic)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.RelCotAb

theorem GlobalTheory.RelCotAb.ev_divMap_pairPt_periodChart : ∀ (k : Type) [CommRing k] (S : Scheme.{0}) (p : S ⟶ Sp k) (D : ℕ) (A : Over S) [GrpObj A]
    [QuasiSeparated A.hom] (g : ℕ) (w : VMetric p (omega A) g) (σ : k →+* ℂ) (c : AlgChart p σ D)
    (τ : V D → Matrix (Fin g) (Fin g) ℂ) (ex : Pt (V D) g → CxPts (A.hom ≫ p) σ), IsPeriodChart w c τ ex →
    ∀ v ∈ c.e.target, ∀ (z u : Fin g → ℂ) (hz : (ex (v, z)).1 ≫ A.hom = (ex (v, z + u)).1 ≫ A.hom)
      (W₁ : A.left.Opens) (h : Γ(A.left, W₁)),
      ev _ σ (GlobalTheory.RelCotAb.divMap A ⁻¹ᵁ W₁) ((GlobalTheory.RelCotAb.divMap A).app W₁ h)
          (GlobalTheory.RelCotAb.pairPt A (ex (v, z)) (ex (v, z + u)) hz) =
        ev (A.hom ≫ p) σ W₁ h (ex (v, u)) := by sorry

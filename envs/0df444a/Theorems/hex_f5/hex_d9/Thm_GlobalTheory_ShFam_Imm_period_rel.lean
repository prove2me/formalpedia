-- Prove2me | Theorems.hex_f5.hex_d9.Thm_GlobalTheory_ShFam_Imm_period_rel
-- name    : GlobalTheory.ShFam.Imm.period_rel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:33:54.210617+00:00
-- url     : https://prove2.me/theorems/f5d90ae6-0a90-5208-9b87-8de33e0cd1c6
-- title:
--   Imm: period rel
-- statement:
--   The Imm construction uses the period rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartDerivativeInjective.lean#L46-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartDerivativeInjective.lean#L46-L68

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_71.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvaluationHolomorphicOnFramesStatement
import Definitions.hex_43.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MatrixFamilyCriticalRowsStatement
import Definitions.hex_4d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodTransformationUnitaryStatement
import Definitions.hex_9d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeBasisDeterminantUnitStatement
import Definitions.hex_1f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameMoebiusRowRelationStatement
import Definitions.hex_25.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformizedFamilyChartIndexStatement
import Definitions.hex_21.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartDerivativeInjective
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Imm
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {r : ℕ} (X : Data E r) {j : ℕ} (hj : j ≤ r)
  (hp : X.p0 = r - j) (ψ : X.Ψ) (Dd : Datum H) (φ : Dd.La ≃ₗ[𝓞 E] X.Λ) {g : ℕ} (ty : Fin g → (E →+* ℂ))
  (ρ : Fin j → Fin g)
include hp

theorem GlobalTheory.ShFam.Imm.period_rel (hρ : Function.Injective ρ) (hty : ∀ i, ty i = ψ.1 ↔ i ∈ Set.range ρ) {x : Frame X.Ψ r}
    (hx : x ∈ X.dom) (hi : ∀ a : Fin j, X.p0 + (a : ℕ) < r) (Pm Q : Dd.La →+ (Fin g → ℂ)) (hPm : IsPeriod Dd ty Pm)
    (hQ : IsPeriod Dd ty Q)
    (hval : ∀ b (a : Fin j), Pm b (ρ a) = ((mat x ψ)⁻¹.mulVec (Data.emb ψ.1 (φ b : Fin r → E))) ⟨X.p0 + a, hi a⟩)
    (gam : Dd.La ≃ₗ[𝓞 E] Dd.La) (h : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (e : ∀ a, Q (gam a) = h (Pm a)) :
    ∃ (Hm : Matrix (Fin j) (Fin j) ℂ) (R : Matrix (Fin j) (Fin j ⊕ Fin (r - j)) ℂ), IsUnit Hm ∧
      R * Matrix.fromRows (moeb (frameCo X hj x ψ) 0) (1 : Matrix (Fin (r - j)) (Fin (r - j)) ℂ) = 0 ∧
      (∃ Rr : Matrix (Fin j ⊕ Fin (r - j)) (Fin j) ℂ, R * Rr = 1) ∧
      ∀ c : Fin r → Dd.La, (Matrix.of fun a l => Q (c l) (ρ a)) =
        (Hm * R) * wm X hj ψ fun l => (φ (gam.symm (c l)) : Fin r → E) := by sorry

-- Prove2me | Theorems.hex_de.hex_4a.Thm_GlobalTheory_CoverFrameMod_exists_isometry_of_cover
-- name    : GlobalTheory.CoverFrameMod.exists_isometry_of_cover
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:25:00.510515+00:00
-- url     : https://prove2.me/theorems/de4aeb7c-b41c-5e61-b4c2-a84fa4c1100d
-- title:
--   Cover Frame Mod: exists isometry of cover
-- statement:
--   The Cover Frame Mod construction uses the exists isometry of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormGenEqOneOfFrOver.lean#L56-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormGenEqOneOfFrOver.lean#L56-L81

import Mathlib
import Definitions.hex_72.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CabsGenEqOneOfNormPin
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_25.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormGenEqOneOfFrOver
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverFrameMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UnifPoint GlobalTheory.LevStab
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {g : ℕ}
variable {D : Datum H} {l l₂ : Level H} {Xo : Moduli D l} {Xo₂ : Moduli D l₂} {σ : KA l →+* ℂ} {σ₂ : KA l₂ →+* ℂ}
  {ty ty₂ : Fin g → (E →+* ℂ)}

theorem GlobalTheory.CoverFrameMod.exists_isometry_of_cover (F₂ : FamilyUnif Xo₂ σ₂ ty₂) (F : FamilyUnif Xo σ ty) {ρ : Xo₂.X ⟶ Xo.X}
    (ν : SABMap Xo₂.univ.t Xo.univ.t ρ) {i : Fin F₂.n} {j : Fin F.n} {P : (F₂.Di i).La →+ (Fin g → ℂ)}
    {P' : (F.Di j).La →+ (Fin g → ℂ)} (hP : IsPeriod (F₂.Di i) ty₂ P) (hP' : IsPeriod (F.Di j) ty P')
    (hu : F₂.u i P ≫ ρ = F.u j P') :
    ∃ (gam : (F₂.Di i).La ≃ₗ[𝓞 E] (F.Di j).La) (h : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ a b, (F.Di j).EF (gam a) (gam b) = (F₂.Di i).EF a b) ∧ (∀ a, P' (gam a) = h (P a)) ∧
      ∀ z, (F.ex j P' (h z)).left = (F₂.ex i P z).left ≫ ν.φ := by sorry

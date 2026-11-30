-- Prove2me | Theorems.hex_f1.hex_82.Thm_GlobalTheory_ThetaLocal_exists_local_section
-- name    : GlobalTheory.ThetaLocal.exists_local_section
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:00:17.65881+00:00
-- url     : https://prove2.me/theorems/f1821cfb-b24e-4e08-add6-f929d9c62ad8
-- title:
--   Theta Local: exists local section
-- statement:
--   The Theta Local construction uses the exists local section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLocalSectionNeZeroOnFibres.lean#L66-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLocalSectionNeZeroOnFibres.lean#L66-L184

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_4f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RegularOfBoundedAtPadicAlgClPoints
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAddExtension
import Definitions.hex_9c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLineBundleOfNormOneGenerators
import Definitions.hex_6e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalSectionNeZeroOnFibres
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory
open GlobalTheory.ThetaLocal
open NormGlue

theorem GlobalTheory.ThetaLocal.exists_local_section {G Z X : Scheme.{0}} (p₁ p₂ : X ⟶ G) [IsIntegral X] (π : X ⟶ Sp ℤ)
    [Flat π] [LocallyOfFiniteType π] (hX : Geo.Tor.IsNormalScheme X) (h : G ⟶ Z) (hp : IsPullback p₁ p₂ h h)
    (M : LB G) (E : M.ι → G.Opens) (hE : ∀ i, E i ≤ M.U i)
    (hne : ∀ i, (M.U i : Set G).Nonempty → (E i : Set G).Nonempty) (t : ∀ i, Γ(G, E i)ˣ)
    (ht : ∀ i k (Y : Scheme.{0}) (r : Y ⟶ G) (y : Y), r y ∈ E i → r y ∈ E k →
      gm r y _ (t i) = gm r y _ (M.g i k) * gm r y _ (t k))
    (Om : Set G) (hδ : ∀ (p : ℕ) [Fact p.Prime] (y : Sp (PadicAlgCl p) ⟶ Z), ∃ δ : ℝ, 0 < δ ∧
      ∀ (b : Sp (OO p) ⟶ G) (i : M.ι), (gPt p ≫ b) ≫ h = y → b (cPt p) ∈ M.U i → Set.range (gPt p ≫ b) ⊆ E i →
        ‖valF (gPt p ≫ b) _ (t i).val‖ ≤ δ ∧ (b (cPt p) ∈ Om → ‖valF (gPt p ≫ b) _ (t i).val‖ = δ))
    (W : G.Opens) (i₀ : M.ι) (hW : W ≤ M.U i₀) (hWO : (W : Set G) ⊆ Om) (hWne : (W : Set G).Nonempty)
    (N : Z.Opens) (b : N.toScheme ⟶ G) (hb : b ≫ h = N.ι) (hbW : ∀ z, b z ∈ W) :
    ∃ σ : LB.Sec (M.pull (h ⁻¹ᵁ N).ι), ∀ z' ∈ N, ∃ x ∈ Out.nonzeroLocus σ, h ((h ⁻¹ᵁ N).ι x) = z' := by sorry

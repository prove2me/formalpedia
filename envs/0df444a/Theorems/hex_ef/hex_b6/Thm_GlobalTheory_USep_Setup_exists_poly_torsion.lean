-- Prove2me | Theorems.hex_ef.hex_b6.Thm_GlobalTheory_USep_Setup_exists_poly_torsion
-- name    : GlobalTheory.USep.Setup.exists_poly_torsion
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T00:29:42.942723+00:00
-- url     : https://prove2.me/theorems/efb6e2e7-3cd7-55d8-a7ba-2b72c17c1824
-- title:
--   Setup: exists poly torsion
-- statement:
--   The Setup construction uses the exists poly torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLiftGenericFibre.lean#L154-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLiftGenericFibre.lean#L154-L181

import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_05.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSysUOver
import Definitions.hex_3f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkLiftFiniteCoverNormalLocal
import Definitions.hex_86.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftFieldPointFiniteSurjectiveAfterExtensi
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFiniteCubeInduction
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoOfIsFiniteOfUniqueLiftOfClassicalPoints
import Definitions.hex_18.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftGenericFibre
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.USep
noncomputable section
open GlobalTheory GlobalTheory.USep GlobalTheory.USep.Setup

theorem GlobalTheory.USep.Setup.exists_poly_torsion (V : Type) [CommRing V] [IsLocalRing V] [IsNoetherianRing V] (P : PolAV (Sp V)) (m : ℕ)
    (hm : 1 ≤ m) :
    ∃ F : Polynomial V, F.Monic ∧ ∀ (V₁ : Type) [CommRing V₁] [IsDomain V₁] (ρ : V →+* V₁) (G : Polynomial V),
      RootsIn ρ (F * G) → ∀ (A : Over (Sp V₁)) [GrpObj A] (φ : A.left ⟶ P.A.left), IsGrpPullback A P.A (spMap ρ) φ →
        ∃ (C : Type) (b : C → (𝟙_ (Over (Sp V₁)) ⟶ A)), Finite C ∧
          ∀ (K : Type) [Field K] (x : Sp K ⟶ Sp V₁) (p : Over.mk x ⟶ A), p ^ m = 1 → ∃ c, p = toUnit _ ≫ b c := by sorry

-- Prove2me | Theorems.hex_ea.hex_7d.Thm_GlobalTheory_GeomPointSections_exists_totalIso
-- name    : GlobalTheory.GeomPointSections.exists_totalIso
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:06:06.921229+00:00
-- url     : https://prove2.me/theorems/ea7d2273-0371-4c3d-8aae-3b62ba7a16ea
-- title:
--   Geom Point Sections: exists total Iso
-- statement:
--   The Geom Point Sections construction uses the exists total Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/SecMInvariantEqBotOrUnivAtGeometricPoint.lean#L304-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/SecMInvariantEqBotOrUnivAtGeometricPoint.lean#L304-L368

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.GeomPointSections
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A']
  {g : A'.left ⟶ A.left}

theorem GlobalTheory.GeomPointSections.exists_totalIso (hg : IsPullback g A'.hom A.hom f)
    (hmul : ∀ (T : Over S') (x y : T ⟶ A'), toBase hg.w (x * y) = toBase hg.w x * toBase hg.w y) :
    ∃ (h : (baseOver S' ⊗ A').left ⟶ (Over.mk f ⊗ A).left) (k : (Over.mk f ⊗ A).left ⟶ (baseOver S' ⊗ A').left),
      k ≫ h = 𝟙 _ ∧ h ≫ k = 𝟙 _ ∧ (snd (baseOver S') A').left ≫ g = h ≫ (snd (Over.mk f) A).left ∧
      h ≫ (fst (Over.mk f) A).left = (fst (baseOver S') A').left ∧
      ∀ x' : baseOver S' ⟶ A', ∃ x : Over.mk f ⟶ A,
        (translPt A' x').left ≫ g = h ≫ (translPt A x).left ∧
        (translT A' x').left ≫ h = h ≫ (translT A x).left := by sorry

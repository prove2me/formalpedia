-- Prove2me | Theorems.hex_de.hex_ce.Thm_GlobalTheory_GenLimit_exists_generator_stage_of_unit_descent
-- name    : GlobalTheory.GenLimit.exists_generator_stage_of_unit_descent
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:24:38.248777+00:00
-- url     : https://prove2.me/theorems/dece8373-be54-5884-8857-46241b3f8a50
-- title:
--   Gen Limit: exists generator stage of unit descent
-- statement:
--   The Gen Limit construction uses the exists generator stage of unit descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/TranslateTrivialEqOneOfFiniteTypePoints.lean#L152-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/TranslateTrivialEqOneOfFiniteTypePoints.lean#L152-L255

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TranslateTrivialEqOneOfFiniteTypePoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.GenLimit
variable {I : Type} [Category.{0} I] [IsCofiltered I] (D : I ⥤ Scheme.{0}) (c : Cone D) (hc : IsLimit c)
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]

theorem GlobalTheory.GenLimit.exists_generator_stage_of_unit_descent [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    {P : Scheme.{0}} (ρ : ∀ j, P ⟶ D.obj j) (hw : ∀ {j i : I} (f : j ⟶ i), ρ j ≫ D.map f = ρ i)
    (H₁ : ∀ {i : I} (U : (D.obj i).Opens) (_ : IsCompact (U : Set (D.obj i))) (s : Γ(P, ρ i ⁻¹ᵁ U)ˣ),
      ∃ (j : I) (f : j ⟶ i) (t : Γ(D.obj j, D.map f ⁻¹ᵁ U)ˣ),
        ∀ z, ρ i z ∈ U → gm (ρ j) z _ t = gm (𝟙 P) z _ s)
    (H₂ : ∀ {i : I} (U : (D.obj i).Opens) (_ : IsCompact (U : Set (D.obj i))) (s t : Γ(D.obj i, U)ˣ),
      (∀ z, ρ i z ∈ U → gm (ρ i) z _ s = gm (ρ i) z _ t) →
      ∃ (j : I) (f : j ⟶ i), ∀ y, D.map f y ∈ U → gm (D.map f) y _ s = gm (D.map f) y _ t)
    {i : I} {M : LB (D.obj i)} (hM : M.IsLB) (h : ∃ t : LB.Gen (M.pull (ρ i)), t.IsGen) :
    ∃ (j : I) (f : j ⟶ i) (t : LB.Gen (M.pull (D.map f))), t.IsGen := by sorry

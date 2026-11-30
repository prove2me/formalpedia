-- Prove2me | Theorems.hex_f5.hex_89.Thm_GlobalTheory_GtDescent_exists_descend
-- name    : GlobalTheory.GtDescent.exists_descend
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:31:59.412536+00:00
-- url     : https://prove2.me/theorems/f589b4f8-db88-428b-aed0-2e2a5f65bed4
-- title:
--   Gt Descent: exists descend
-- statement:
--   The Gt Descent construction uses the exists descend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsAdicCompleteOfNe.lean#L146-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsAdicCompleteOfNe.lean#L146-L205

import Mathlib
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsAdicCompleteOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GtDescent
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {T T' : Over (Spec (CommRingCat.of R))}

theorem GlobalTheory.GtDescent.exists_descend (ρ : T' ⟶ T) (hi : Function.Injective ρ.left.appTop.hom) (ξ' : GtPt D T') (b : T ⟶ D.P.A)
    (hb : ρ ≫ b = ξ'.b) (S : Set D.X) (hS : AddSubmonoid.closure S = ⊤)
    (h : ∀ χ ∈ S, ∃ s : LB.Gen (LB.LinComb D.P.L (DegPre.gtφT D T b χ) DegPre.gtε), s.IsGen ∧
      ∀ z J, Good D.P.L z J → val s ρ.left z J = val (ξ'.s χ) (𝟙 _) z J) :
    ∃ ξ : GtPt D T, ξ.b = b ∧ ∀ χ z J, Good D.P.L z J → val (ξ.s χ) ρ.left z J = val (ξ'.s χ) (𝟙 _) z J := by sorry

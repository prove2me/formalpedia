-- Prove2me | Theorems.hex_fa.hex_05.Thm_GlobalTheory_FrameMove_isTorsFrame_move
-- name    : GlobalTheory.FrameMove.isTorsFrame_move
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:04:42.084764+00:00
-- url     : https://prove2.me/theorems/fa05897a-1ffa-5e73-9512-180c43b5644b
-- title:
--   Frame Move: is Tors Frame move
-- statement:
--   The Frame Move construction uses the is Tors Frame move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFramesOnUniformisedModelFibre.lean#L123-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFramesOnUniformisedModelFibre.lean#L123-L177

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_9a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFramesOnUniformisedModelFibre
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.UT
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FrameMove
open GlobalTheory.ConstFam
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {P : PolAV S} {P' : PolAV S'} {φ : P'.A.left ⟶ P.A.left}
  {w : LB.Iso P'.L (P.L.pull φ)} {T : Over S} {T' : Over S'} {h : T'.left ⟶ T.left}

theorem GlobalTheory.FrameMove.isTorsFrame_move (gp : IsGrpPullback P'.A P.A f φ) (hw : w.IsGen)
    {rig : LB.Gen (P.L.pull (eSec P.A))} {rig' : LB.Gen (P'.L.pull (eSec P'.A))}
    (hr : ∀ (Z : Scheme.{0}) (r : Z ⟶ (𝟙_ (Over S')).left) (z : Z) J J', Good P.L z J → Good P'.L z J' →
      rval rig (r ≫ f) z J = wVal w z J J' (r ≫ eSec P'.A) * rval rig' r z J')
    {x : T ⟶ P.A} {x' : T' ⟶ P'.A} (hx : x'.left ≫ φ = h ≫ x.left) {n : ℕ} {τ} (H : IsTorsFrame P rig n x τ)
    {τ' : LB.Gen (LB.LinComb P'.L (Y := T'.left) (K := Fin 1) (fun _ => x'.left) (fun _ => 1))} (hτ' : τ'.IsGen)
    (ht : ∀ (z : T'.left) J J', Good P.L z J → Good P'.L z J' →
      val τ h z J = wVal w z J J' x'.left * val τ' (𝟙 _) z J') : IsTorsFrame P' rig' n x' τ' := by sorry

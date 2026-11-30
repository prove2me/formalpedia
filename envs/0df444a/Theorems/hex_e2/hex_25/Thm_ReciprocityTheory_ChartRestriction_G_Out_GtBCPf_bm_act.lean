-- Prove2me | Theorems.hex_e2.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_Out_GtBCPf_bm_act
-- name    : ReciprocityTheory.ChartRestriction.G.Out.GtBCPf.bm_act
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T17:58:48.817461+00:00
-- url     : https://prove2.me/theorems/e2252541-7d10-54e3-b4b6-b95ebddf653f
-- title:
--   Gt BCPf: bm act
-- statement:
--   The Gt BCPf construction uses the bm act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ExtensionDescent/ChartPullbacks/BaseChangeKernels/UnitsEq.lean#L132-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ExtensionDescent/ChartPullbacks/BaseChangeKernels/UnitsEq.lean#L132-L147

import Definitions.hex_1c.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_PreLe
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_e2.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_UnitsEq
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Out.GtBCPf
open Semi Geo.Tor PullGtPf
variable {S S' : Scheme.{0}} (f : S' ⟶ S) (X : Type) [AddCommGroup X] {G : Over S} [GrpObj G]

theorem ReciprocityTheory.ChartRestriction.G.Out.GtBCPf.bm_act (i : splitTorus S X ⟶ G) :
    (lift (fst (splitTorus S' X) ((Over.pullback f).obj G) ≫ iB f X i)
        (snd (splitTorus S' X) ((Over.pullback f).obj G)) ≫ μ[(Over.pullback f).obj G]).left ≫
      pullback.fst G.hom f =
    bm f X ≫ (lift (fst (splitTorus S X) G ≫ i) (snd (splitTorus S X) G) ≫ μ[G]).left := by sorry

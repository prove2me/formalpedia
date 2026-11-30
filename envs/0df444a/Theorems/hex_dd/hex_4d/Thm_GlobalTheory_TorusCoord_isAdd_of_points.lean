-- Prove2me | Theorems.hex_dd.hex_4d.Thm_GlobalTheory_TorusCoord_isAdd_of_points
-- name    : GlobalTheory.TorusCoord.isAdd_of_points
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T07:08:14.090181+00:00
-- url     : https://prove2.me/theorems/dd4d937e-c8e9-4c9e-8551-312896aa769c
-- title:
--   Torus Coord: is Add of points
-- statement:
--   The Torus Coord construction uses the is Add of points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsRatioPoints.lean#L299-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsRatioPoints.lean#L299-L315

import Mathlib
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_b3.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ESecStruct
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorusCoord
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (g : GtCoord I D e G)

theorem GlobalTheory.TorusCoord.isAdd_of_points (hGF : GlobalFnsSt) {T : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))}
    (x x' : T ⟶ thickObj R I e G) (p p' p'' : GtPt D ((Over.map (thick R I e)).obj T))
    (hb : p.b = (Over.map (thick R I e)).map x ≫ g.pG)
    (hs : ∀ χ, LB.Gen.Corr D.P.L _ _ _ _ (p.s χ) (LB.pullGen D.P.L _ _ (g.t χ) x.left))
    (hb' : p'.b = (Over.map (thick R I e)).map x' ≫ g.pG)
    (hs' : ∀ χ, LB.Gen.Corr D.P.L _ _ _ _ (p'.s χ) (LB.pullGen D.P.L _ _ (g.t χ) x'.left))
    (hb'' : p''.b = (Over.map (thick R I e)).map (x * x') ≫ g.pG)
    (hs'' : ∀ χ, LB.Gen.Corr D.P.L _ _ _ _ (p''.s χ) (LB.pullGen D.P.L _ _ (g.t χ) (x * x').left)) :
    GtPt.IsAdd p p' p'' := by sorry

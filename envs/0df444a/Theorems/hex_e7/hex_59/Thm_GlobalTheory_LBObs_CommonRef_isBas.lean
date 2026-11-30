-- Prove2me | Theorems.hex_e7.hex_59.Thm_GlobalTheory_LBObs_CommonRef_isBas
-- name    : GlobalTheory.LBObs.CommonRef.isBas
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:10:31.622606+00:00
-- url     : https://prove2.me/theorems/e759f541-b67f-5623-a058-fdee42cd7ab5
-- title:
--   Common Ref: is Bas
-- statement:
--   The Common Ref construction uses the is Bas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommonRefinement.lean#L58-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommonRefinement.lean#L58-L69

import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_c5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRefinement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LBObs
open GlobalTheory.LBObs.CommonRef
variable {X : Scheme.{0}} {C C' : Type} [Category.{0} C] [Category.{0} C'] [Quiver.IsThin C] [Quiver.IsThin C']
  {G : C ⥤ AffOp X} {G' : C' ⥤ AffOp X}
variable (G G')

theorem GlobalTheory.LBObs.CommonRef.isBas (hG : IsBas (opOf G)) (hG' : IsBas (opOf G')) : IsBas (opOf (opn G G')) := by sorry

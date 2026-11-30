-- Prove2me | Theorems.hex_fd.hex_0d.Thm_GlobalTheory_LieAway_pushR_add
-- name    : GlobalTheory.LieAway.pushR_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:31:09.582507+00:00
-- url     : https://prove2.me/theorems/fd0ded3f-d553-5809-af38-ccc00492c03e
-- title:
--   Lie Away: push R add
-- statement:
--   The Lie Away construction uses the push R add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTangentIffTanS.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTangentIffTanS.lean#L91-L93

import Mathlib
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_7f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTangentIffTanS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieAway
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] (r : R)
variable {O O' : Type} [CommRing O] [CommRing O'] [IsCommMonObj G] (a : OAct O G)
  (a' : OAct O' (Chart.Gs G r))

theorem GlobalTheory.LieAway.pushR_add (y z : GlobalTheory.Serre.Lie a') :
    Chart.pushR G (y + z).hom = Chart.pushR G y.hom * Chart.pushR G z.hom := by sorry

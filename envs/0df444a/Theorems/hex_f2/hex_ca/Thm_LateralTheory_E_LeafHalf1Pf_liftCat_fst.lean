-- Prove2me | Theorems.hex_f2.hex_ca.Thm_LateralTheory_E_LeafHalf1Pf_liftCat_fst
-- name    : LateralTheory.E.LeafHalf1Pf.liftCat_fst
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:56:03.842008+00:00
-- url     : https://prove2.me/theorems/f2ca2199-d1bf-529f-a915-64fabc91cfd1
-- title:
--   Leaf Half1 Pf: lift Cat fst
-- statement:
--   The Leaf Half1 Pf construction uses the lift Cat fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L160-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L160-L165

import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc
import Definitions.hex_26.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_UnimodularBlockEqToHomValEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafHalf1Pf

theorem LateralTheory.E.LeafHalf1Pf.liftCat_fst {E : Spc} {C D : CommRingCat.{0} ⥤ Cat.{0,0}} (V : E ⟶ ofCat C) (W : E ⟶ ofCat D) :
    liftCat V W ≫ ofCatMap (fstNat C D) = V := by sorry

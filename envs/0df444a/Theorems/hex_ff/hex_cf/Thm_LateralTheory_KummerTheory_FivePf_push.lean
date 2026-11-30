-- Prove2me | Theorems.hex_ff.hex_cf.Thm_LateralTheory_KummerTheory_FivePf_push
-- name    : LateralTheory.KummerTheory.FivePf.push
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:27:00.46214+00:00
-- url     : https://prove2.me/theorems/ffcf9389-538c-561f-9f1f-b67038907fd7
-- title:
--   Five Pf: push
-- statement:
--   The Five Pf construction uses the push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FivePf.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FivePf.lean#L31-L33

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_d9.hex_b7.Def_Development_EtaleCohomology_KummerTheory_FivePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.FivePf
open LateralTheory.KummerTheory.ContCut
variable {K : Type 1} [Category.{0} K]
variable {J : Type} [SmallCategory J] {D : J ⥤ K}

theorem LateralTheory.KummerTheory.FivePf.push (G : K ⥤ AddCommGrpCat.{1}) (c : Cocone D) {j k : J} (f : j ⟶ k) (y : G.obj (D.obj j)) :
    (G.map (c.ι.app k)).hom ((G.map (D.map f)).hom y) = (G.map (c.ι.app j)).hom y := by sorry

-- Prove2me | Theorems.hex_ea.hex_a1.Thm_LateralTheory_KummerTheory_FivePf_mapc
-- name    : LateralTheory.KummerTheory.FivePf.mapc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:27:00.524029+00:00
-- url     : https://prove2.me/theorems/eaa183fa-14c4-5ab2-97d0-a12cb301c776
-- title:
--   Five Pf: mapc
-- statement:
--   The Five Pf construction uses the mapc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FivePf.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FivePf.lean#L11-L13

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

theorem LateralTheory.KummerTheory.FivePf.mapc (G : K ⥤ AddCommGrpCat.{1}) {a b d : K} (f : a ⟶ b) (g : b ⟶ d) (x : G.obj a) :
    (G.map g).hom ((G.map f).hom x) = (G.map (f ≫ g)).hom x := by sorry

-- Prove2me | Theorems.hex_e0.hex_c0.Thm_LateralTheory_KummerTheory_FivePf_Five_of
-- name    : LateralTheory.KummerTheory.FivePf.Five_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:27:00.162019+00:00
-- url     : https://prove2.me/theorems/e0c0c34d-62dd-52d0-aa57-74bd42be6878
-- title:
--   Five Pf: Five of
-- statement:
--   The Five Pf construction uses the Five of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FivePf.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FivePf.lean#L90-L93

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

theorem LateralTheory.KummerTheory.FivePf.Five_of : LateralTheory.KummerTheory.ContCut.Five := by sorry

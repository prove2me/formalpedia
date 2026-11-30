-- Prove2me | Theorems.hex_ee.hex_bd.Thm_LateralTheory_KummerTheory_ZHomPf_ZHom_of
-- name    : LateralTheory.KummerTheory.ZHomPf.ZHom_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:35:05.378957+00:00
-- url     : https://prove2.me/theorems/eebdb6ce-716c-5224-b0d2-89b8b6ea5f59
-- title:
--   ZHom Pf: ZHom of
-- statement:
--   The ZHom Pf construction uses the ZHom of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ZHomPf.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ZHomPf.lean#L17-L24

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_8e.hex_1f.Def_Development_EtaleCohomology_KummerTheory_ZHomPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ZHomPf

theorem LateralTheory.KummerTheory.ZHomPf.ZHom_of : LateralTheory.KummerTheory.BockCut.ZHom := by sorry

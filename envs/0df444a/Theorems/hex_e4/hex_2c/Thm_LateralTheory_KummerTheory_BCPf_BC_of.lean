-- Prove2me | Theorems.hex_e4.hex_2c.Thm_LateralTheory_KummerTheory_BCPf_BC_of
-- name    : LateralTheory.KummerTheory.BCPf.BC_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:27:42.123143+00:00
-- url     : https://prove2.me/theorems/e42c2423-048d-5b0a-b08c-db445af48656
-- title:
--   BCPf: BC of
-- statement:
--   The BCPf construction uses the BC of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/BcHomIsPullback.lean#L38-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/BcHomIsPullback.lean#L38-L55

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_8c.hex_cf.Def_Development_EtaleCohomology_KummerTheory_BcHomIsPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.BCPf
open LateralTheory.KummerTheory.ContCut

theorem LateralTheory.KummerTheory.BCPf.BC_of : BC := by sorry

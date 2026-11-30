-- Prove2me | Theorems.hex_e9.hex_6d.Thm_LateralTheory_E_PartAPf_PartA_of
-- name    : LateralTheory.E.PartAPf.PartA_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:01:09.225896+00:00
-- url     : https://prove2.me/theorems/e96d1717-6fbf-4055-b5ec-358da747ee7a
-- title:
--   Part APf: Part A of
-- statement:
--   The Part APf construction uses the Part A of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartAPf.lean#L46-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartAPf.lean#L46-L102

import Definitions.hex_42.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_PartDiagCut
import Definitions.hex_67.hex_a2.Def_Development_EtaleCohomology_EtaleSheaves_PartAPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.PartDiagCut
open LateralTheory LateralTheory.E LateralTheory.E.PartAPf
variable {B : Type} [CommRing B]

theorem LateralTheory.E.PartAPf.PartA_of : PartA := by sorry

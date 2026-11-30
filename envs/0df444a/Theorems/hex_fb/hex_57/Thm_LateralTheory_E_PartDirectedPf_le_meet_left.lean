-- Prove2me | Theorems.hex_fb.hex_57.Thm_LateralTheory_E_PartDirectedPf_le_meet_left
-- name    : LateralTheory.E.PartDirectedPf.le_meet_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:01:17.220418+00:00
-- url     : https://prove2.me/theorems/fb57ae5c-42f4-5c1c-a25b-1b8258d5b8e1
-- title:
--   Part Directed Pf: le meet left
-- statement:
--   The Part Directed Pf construction uses the le meet left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartDirectedPf.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartDirectedPf.lean#L52-L58

import Definitions.hex_42.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_PartDiagCut
import Definitions.hex_90.hex_e1.Def_Development_EtaleCohomology_EtaleSheaves_PartDirectedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.PartDirectedPf
local notation "PT" => LateralTheory.E.PartDiagCut.Part
variable {A : Type} [CommRing A]

theorem LateralTheory.E.PartDirectedPf.le_meet_left (P Q : PT A) : P ≤ meet P Q := by sorry

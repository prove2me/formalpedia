-- Prove2me | Theorems.hex_fe.hex_d1.Thm_LateralTheory_E_E4_sh_of_isAlgClosed
-- name    : LateralTheory.E.E4.sh_of_isAlgClosed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:25:41.310279+00:00
-- url     : https://prove2.me/theorems/fed1c5d6-8a8d-5592-8c20-55110b679005
-- title:
--   E4: sh of is Alg Closed
-- statement:
--   The E4 construction uses the sh of is Alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPtPf.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPtPf.lean#L46-L51

import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_f1.hex_66.Def_Development_EtaleCohomology_EtaleSheaves_LeafPtPf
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
open LateralTheory LateralTheory.E LateralTheory.E.E4

theorem LateralTheory.E.E4.sh_of_isAlgClosed (k : Type) [Field k] [IsAlgClosed k] : SH k := by sorry

-- Prove2me | Theorems.hex_e1.hex_99.Thm_LateralTheory_E_E4_LeafComp_of
-- name    : LateralTheory.E.E4.LeafComp_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:25:47.935076+00:00
-- url     : https://prove2.me/theorems/e1999474-a39d-574b-9a16-22dabcdbca25
-- title:
--   E4: Leaf Comp of
-- statement:
--   The E4 construction uses the Leaf Comp of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCompPf.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCompPf.lean#L15-L18

import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_d2.hex_3e.Def_Development_EtaleCohomology_EtaleSheaves_LeafCompPf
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

theorem LateralTheory.E.E4.LeafComp_of (hC : LeafCoprod) (hG : LeafCompGeom) : LeafComp := by sorry

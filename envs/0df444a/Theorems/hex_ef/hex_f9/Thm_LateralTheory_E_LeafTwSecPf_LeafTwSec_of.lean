-- Prove2me | Theorems.hex_ef.hex_f9.Thm_LateralTheory_E_LeafTwSecPf_LeafTwSec_of
-- name    : LateralTheory.E.LeafTwSecPf.LeafTwSec_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:38:32.563225+00:00
-- url     : https://prove2.me/theorems/eff9ba61-34d7-56d0-ade1-e3bff8e54d60
-- title:
--   Leaf Tw Sec Pf: Leaf Tw Sec of
-- statement:
--   The Leaf Tw Sec Pf construction uses the Leaf Tw Sec of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwSecPf.lean#L47-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwSecPf.lean#L47-L59

import Definitions.hex_d4.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwistPf
import Definitions.hex_18.hex_3d.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwSecPf

theorem LateralTheory.E.LeafTwSecPf.LeafTwSec_of (h : LeafTwLB) : LateralTheory.E.LeafTwistPf.LeafTwSec := by sorry

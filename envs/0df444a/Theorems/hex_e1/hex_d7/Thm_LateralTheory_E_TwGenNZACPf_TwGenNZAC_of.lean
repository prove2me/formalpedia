-- Prove2me | Theorems.hex_e1.hex_d7.Thm_LateralTheory_E_TwGenNZACPf_TwGenNZAC_of
-- name    : LateralTheory.E.TwGenNZACPf.TwGenNZAC_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:35.504118+00:00
-- url     : https://prove2.me/theorems/e1d75eeb-ba56-558d-aca5-0438ff8f9eb1
-- title:
--   Tw Gen NZACPf: Tw Gen NZAC of
-- statement:
--   The Tw Gen NZACPf construction uses the Tw Gen NZAC of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwGenNZACPf.lean#L102-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwGenNZACPf.lean#L102-L124

import Definitions.hex_88.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_LCBijPf
import Definitions.hex_f5.hex_a3.Def_Development_EtaleCohomology_EtaleSheaves_TwGenNZACPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.TwGenNZACPf

theorem LateralTheory.E.TwGenNZACPf.TwGenNZAC_of : LateralTheory.E.LCBijPf.TwGenNZAC := by sorry

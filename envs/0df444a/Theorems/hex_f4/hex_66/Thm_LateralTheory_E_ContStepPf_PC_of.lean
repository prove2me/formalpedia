-- Prove2me | Theorems.hex_f4.hex_66.Thm_LateralTheory_E_ContStepPf_PC_of
-- name    : LateralTheory.E.ContStepPf.PC_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:53:55.219715+00:00
-- url     : https://prove2.me/theorems/f466de76-08c5-5dd7-aa74-cc1262bbee5c
-- title:
--   Cont Step Pf: PC of
-- statement:
--   The Cont Step Pf construction uses the PC of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ContStepPf.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ContStepPf.lean#L19-L21

import Definitions.hex_95.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_ContPf
import Definitions.hex_62.hex_dd.Def_Development_EtaleCohomology_EtaleSheaves_ContStepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf
open LateralTheory LateralTheory.E LateralTheory.E.ContStepPf

theorem LateralTheory.E.ContStepPf.PC_of {X0 : Scheme.{0}} (h1 : PCS X0) (h2 : PCK X0) : PC X0 := by sorry

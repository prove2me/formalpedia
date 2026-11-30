-- Prove2me | Theorems.hex_e3.hex_c1.Thm_LateralTheory_E_LMonicPf_LMonic_of
-- name    : LateralTheory.E.LMonicPf.LMonic_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:57:59.498819+00:00
-- url     : https://prove2.me/theorems/e3c1ce0c-d7a2-5e9a-b8fd-533ec6d7512d
-- title:
--   LMonic Pf: LMonic of
-- statement:
--   The LMonic Pf construction uses the LMonic of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LMonicPf.lean#L17-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LMonicPf.lean#L17-L45

import Definitions.hex_da.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_HensIdemCut
import Definitions.hex_d4.hex_8a.Def_Development_EtaleCohomology_EtaleSheaves_LMonicPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.LMonicPf

theorem LateralTheory.E.LMonicPf.LMonic_of : LateralTheory.E.HensIdemCut.LMonic := by sorry

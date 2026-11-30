-- Prove2me | Theorems.hex_fa.hex_26.Thm_LateralTheory_E_LCMapPf_lcSep
-- name    : LateralTheory.E.LCMapPf.lcSep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:57:57.96113+00:00
-- url     : https://prove2.me/theorems/fa26178e-67a7-51bc-9f9e-5e9fea0a318c
-- title:
--   LCMap Pf: lc Sep
-- statement:
--   The LCMap Pf construction uses the lc Sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LCMapPf.lean#L144-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LCMapPf.lean#L144-L146

import Definitions.hex_83.hex_53.Def_Development_EtaleCohomology_EtaleSheaves_LocallyConstantH0
import Definitions.hex_15.hex_24.Def_Development_EtaleCohomology_EtaleSheaves_LCMapPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LCMapPf

theorem LateralTheory.E.LCMapPf.lcSep : LCSep := by sorry

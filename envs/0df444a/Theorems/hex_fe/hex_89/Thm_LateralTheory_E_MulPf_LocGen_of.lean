-- Prove2me | Theorems.hex_fe.hex_89.Thm_LateralTheory_E_MulPf_LocGen_of
-- name    : LateralTheory.E.MulPf.LocGen_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:25:25.444721+00:00
-- url     : https://prove2.me/theorems/fe89686b-f6fc-52d6-b926-d8763a3c5706
-- title:
--   Mul Pf: Loc Gen of
-- statement:
--   The Mul Pf construction uses the Loc Gen of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UliftSmulEq.lean#L72-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UliftSmulEq.lean#L72-L108

import Definitions.hex_4e.hex_8a.Def_Development_EtaleCohomology_EtaleSheaves_TwTrivPf
import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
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
open LateralTheory LateralTheory.E LateralTheory.E.MulPf

theorem LateralTheory.E.MulPf.LocGen_of (hR : RootPow) : LocGen := by sorry

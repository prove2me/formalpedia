-- Prove2me | Theorems.hex_ea.hex_8d.Thm_LateralTheory_E_E4_lgi_adjoin_le
-- name    : LateralTheory.E.E4.lgi_adjoin_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:20:54.955802+00:00
-- url     : https://prove2.me/theorems/ea8d44bd-966a-4714-af47-08eeb853b000
-- title:
--   E4: lgi adjoin le
-- statement:
--   The E4 construction uses the lgi adjoin le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOrdInfHomPf.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOrdInfHomPf.lean#L71-L76

import Mathlib
import Definitions.hex_cf.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafOrdInfHomPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4
open Polynomial
open Polynomial

theorem LateralTheory.E.E4.lgi_adjoin_le {k L : Type} [Field k] [Field L] [Algebra k L] (s c : L) (hc : c ∈ Algebra.adjoin k {s})
    (hc0 : c ≠ 0) : Algebra.adjoin k {s, c⁻¹} ≤ lgiDen (Algebra.adjoin k {s}) c hc := by sorry

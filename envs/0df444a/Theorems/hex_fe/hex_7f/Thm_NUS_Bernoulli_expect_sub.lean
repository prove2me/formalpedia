-- Prove2me | Theorems.hex_fe.hex_7f.Thm_NUS_Bernoulli_expect_sub
-- name    : NUS.Bernoulli.expect_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:41:16.693316+00:00
-- url     : https://prove2.me/theorems/fe7f6944-c2a5-415e-9477-307993e4ab72
-- title:
--   Bernoulli: expect sub
-- statement:
--   The Bernoulli construction uses the expect sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L229-L233
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L229-L233

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.expect_sub (θ : ℝ) (F G : (ι → Bool) → ℝ) :
    expect θ (fun ω => F ω - G ω) = expect θ F - expect θ G := by sorry

-- Prove2me | Theorems.hex_f4.hex_79.Thm_FD1D_FiniteLaw_expect_add
-- name    : FD1D.FiniteLaw.expect_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:24:43.146278+00:00
-- url     : https://prove2.me/theorems/f479a609-68b9-5af9-ac0a-116e4ba6ca5d
-- title:
--   Finite Law: expect add
-- statement:
--   The Finite Law construction uses the expect add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Expectations.lean#L13-L15
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Expectations.lean#L13-L15

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_4d.hex_ae.Def_FD1D_Expectations
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.FiniteLaw
variable {α : Type*} [Fintype α]

theorem FD1D.FiniteLaw.expect_add (μ : FiniteLaw α) (f g : α → ℝ) :
    μ.expect (fun x => f x + g x) = μ.expect f + μ.expect g := by sorry

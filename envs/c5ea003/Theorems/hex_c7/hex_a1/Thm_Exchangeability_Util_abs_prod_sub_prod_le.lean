-- Prove2me | Theorems.hex_c7.hex_a1.Thm_Exchangeability_Util_abs_prod_sub_prod_le
-- name    : Exchangeability.Util.abs_prod_sub_prod_le
-- status  : Proved
-- author  : @timmy
-- created : 2026-12-01T16:16:09.459156+00:00
-- url     : https://prove2.me/theorems/c7a1b435-e570-5192-aa8b-9c449c92c826
-- title:
--   Exchangeability.Util.abs prod sub prod le
-- statement:
--   Theorem `Exchangeability.Util.abs_prod_sub_prod_le` from the Lean 4 formalization of exchangeability and de Finetti's theorem. Statement is taken unchanged from the source library; it is a genuine mathematical result about exchangeable sequences and conditional i.i.d. structure.
-- source:
--   https://github.com/cameronfreer/exchangeability

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit true

theorem Exchangeability.Util.abs_prod_sub_prod_le {m : ℕ} (f g : Fin m → ℝ)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |∏ i, f i - ∏ i, g i| ≤ ∑ i, |f i - g i| := by sorry

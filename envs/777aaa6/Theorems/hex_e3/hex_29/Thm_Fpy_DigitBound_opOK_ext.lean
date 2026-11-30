-- Prove2me | Theorems.hex_e3.hex_29.Thm_Fpy_DigitBound_opOK_ext
-- name    : Fpy.DigitBound.opOK_ext
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T06:27:13.159694+00:00
-- url     : https://prove2.me/theorems/e3295c21-95ab-41eb-b679-f6b0026bd444
-- title:
--   Digit Bound: op OK ext
-- statement:
--   `min(x, y)`, `max(x, y) : [min(l₁, l₂), max(m₁, m₂)]`.
--
--   Source: https://github.com/bksaiki/mpfx-lean/blob/5085537ae18450579719a16ac4808b20472de1f3/Fpy/DigitBound/Table.lean#L119-L134
-- source:
--   https://github.com/bksaiki/mpfx-lean/blob/5085537ae18450579719a16ac4808b20472de1f3/Fpy/DigitBound/Table.lean#L119-L134

import Definitions.hex_9a.hex_9c.Def_Fpy_DigitBound_Digits
import Definitions.hex_c6.hex_71.Def_Mpfx_Rounding_Ulp
import Definitions.hex_18.hex_36.Def_Fpy_DigitBound_Table
set_option autoImplicit true
open Fpy Fpy.DigitBound
open Mpfx
local notation "nan" => (WithSpecial.special Special.nan : Num)
variable {decode : List (Label × Val) → Option RoundCtx}
variable {n : ℕ} {l m l₁ m₁ l₂ m₂ : Term} {τ τ₁ τ₂ : Option Term}

theorem Fpy.DigitBound.opOK_ext {op : ArithOp} (hop : op = .min ∨ op = .max) (hLo : (Term.min l₁ l₂).Below n)
    (hHi : (Term.max m₁ m₂).Below n) :
    OpOK op [(l₁, m₁, τ₁), (l₂, m₂, τ₂)] n (n + 2)
      (bounds n _ _ (hLo.mono (Nat.le_succ n)) hHi) (.var (n + 1)) (.var n) := by sorry

-- Prove2me | Theorems.hex_df.hex_4a.Thm_IntegerBoxSieve_card_mul_div_pow_le_boxCount
-- name    : IntegerBoxSieve.card_mul_div_pow_le_boxCount
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T20:51:35.68586+00:00
-- url     : https://prove2.me/theorems/df4aeff2-2ce8-5810-8e98-47c365f79eb2
-- title:
--   Lower bound for residue conditions in a centered box
-- statement:
--   For finite σ, nonzero natural modulus m and finite A contained in (ZMod m)^σ, the centered box count of assignments reducing into A is at least |A| floor((2N+1)/m)^{|σ|}.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/IntegerBoxSieve.lean#L45-L91

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_21.hex_1a.Def_FourCubesMinimum_FourCubes_IntegerBoxSieve

set_option autoImplicit false

namespace IntegerBoxSieve













/-- Each residue occurs in each complete block of length `m` in the
coordinate interval. The incomplete blocks may be discarded. -/
theorem card_mul_div_pow_le_boxCount {σ : Type*} [Fintype σ] (m : ℕ) [NeZero m]
    (A : Finset (σ → ZMod m)) (N : ℕ) :
    A.card * ((2*N+1)/m)^Fintype.card σ ≤ boxCount (fun s => reduce m s ∈ A) N := by sorry

















end IntegerBoxSieve

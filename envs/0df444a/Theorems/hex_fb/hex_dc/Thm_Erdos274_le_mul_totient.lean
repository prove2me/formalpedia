-- Prove2me | Theorems.hex_fb.hex_dc.Thm_Erdos274_le_mul_totient
-- name    : Erdos274.le_mul_totient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:14:03.728538+00:00
-- url     : https://prove2.me/theorems/fbdc7248-6ef2-525b-ac16-cd4f3c6e4468
-- title:
--   Erdos274: le mul totient
-- statement:
--   If every prime factor of `d` is at most `M`, then `d ≤ M * φ(d)`.
--   Induction on the largest prime factor `q` of `d`: writing `d = q ^ e * d'`
--   with `q ∤ d'`, the totient is multiplicative and `d' ≤ (q - 1) * φ(d')`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L334-L384
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L334-L384

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset

theorem Erdos274.le_mul_totient :
    ∀ {d : ℕ}, 0 < d → ∀ {M : ℕ}, 1 ≤ M →
      (∀ q ∈ d.primeFactors, q ≤ M) → d ≤ M * d.totient := by sorry

-- Prove2me | Theorems.hex_f2.hex_f1.Thm_Nikodym_LowerBound_exists_slice_stable
-- name    : Nikodym.LowerBound.exists_slice_stable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:47:16.022252+00:00
-- url     : https://prove2.me/theorems/f2f1be89-5de6-5acc-82c2-946625f00ee5
-- title:
--   Lower Bound: exists slice stable
-- statement:
--   Blueprint A03: the antitone chain of slices of a divisor-closed set stabilizes (Dickson's
--   lemma: `Fin N → ℕ` is well-quasi-ordered).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HilbertPolynomial.lean#L208-L230
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HilbertPolynomial.lean#L208-L230

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Polynomial Filter
variable {N : ℕ}

theorem Nikodym.LowerBound.exists_slice_stable {S : Set (Fin (N + 1) → ℕ)}
    (hS : ∀ α ∈ S, ∀ β : Fin (N + 1) → ℕ, (∀ i, β i ≤ α i) → β ∈ S) :
    ∃ J : ℕ, ∀ j, J ≤ j → slice S j = slice S J := by sorry

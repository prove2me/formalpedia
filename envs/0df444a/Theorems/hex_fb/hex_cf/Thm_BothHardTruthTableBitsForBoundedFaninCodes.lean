-- Prove2me | Theorems.hex_fb.hex_cf.Thm_BothHardTruthTableBitsForBoundedFaninCodes
-- name    : BothHardTruthTableBitsForBoundedFaninCodes
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-02T15:01:43.845907+00:00
-- url     : https://prove2.me/theorems/fbcf6920-c245-517f-a3e6-a018dcefb16e
-- title:
--   Both prescribed bits occur among truth tables outside a bounded fan-in circuit encoding
-- statement:
--   For every n ≥ 16 let s = floor(sqrt(2^n)). Each of s slots specifies a binary Boolean gate and two wire indices among n+s+2; there is one output wire. For every interpretation of these codes as Boolean functions, every input and either prescribed output bit have a truth table outside the image realizing that bit. Topologically ordered fan-in-two circuits of at most s gates embed by padding (constants are allowed). This excludes only pointwise, single-bit existential hard-table witnesses.
-- source:
--   Elementary circuit description counting and finite pigeonhole; all parameters and proof supplied here.

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

theorem BothHardTruthTableBitsForBoundedFaninCodes (n : ℕ) (hn : 16 ≤ n) :
    let s := (2^n).sqrt
    let W := Fin (n+s+2)
    let C := (Fin s → (Bool → Bool → Bool) × W × W) × W
    let X := Fin n → Bool
    ∀ eval : C → X → Bool, ∀ x : X, ∀ b : Bool,
      ∃ f : X → Bool, f x = b ∧ ∀ c : C, eval c ≠ f := by sorry

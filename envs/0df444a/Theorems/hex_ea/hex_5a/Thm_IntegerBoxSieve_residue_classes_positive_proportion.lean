-- Prove2me | Theorems.hex_ea.hex_5a.Thm_IntegerBoxSieve_residue_classes_positive_proportion
-- name    : IntegerBoxSieve.residue_classes_positive_proportion
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:19:54.242159+00:00
-- url     : https://prove2.me/theorems/ea5a4562-c320-5137-9aee-87830b963ae4
-- title:
--   Positive proportion of prescribed residue classes in a large box
-- statement:
--   For a nonzero natural modulus m, finite coordinate index set σ, set A of residue assignments and N≥m, the number of integral assignments in the centered radius-N box reducing into A is at least |A|/(2m)^|σ| times the total box cardinality, as a rational inequality.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/IntegerBoxSieve.lean#L93-L126

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_21.hex_1a.Def_FourCubesMinimum_FourCubes_IntegerBoxSieve
import Theorems.hex_df.hex_4a.Thm_IntegerBoxSieve_card_mul_div_pow_le_boxCount

set_option autoImplicit false

namespace IntegerBoxSieve















/-- A uniform lower bound on the proportion in boxes with side length at
least twice the modulus. -/
theorem residue_classes_positive_proportion {σ : Type*} [Fintype σ] (m : ℕ) [NeZero m]
    (A : Finset (σ → ZMod m)) (N : ℕ) (hN : m ≤ N) :
    ((A.card : ℚ) / ((2*m : ℕ) : ℚ)^Fintype.card σ) * (box σ N).card ≤
      (boxCount (fun s => reduce m s ∈ A) N : ℚ) := by sorry















end IntegerBoxSieve

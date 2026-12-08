-- Prove2me | Theorems.hex_fb.hex_8c.Thm_Turing1936_correction_A
-- name    : Turing1936.correction_A
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:06.116997+00:00
-- url     : https://prove2.me/theorems/fb8c89bd-e457-577b-992d-27395c5f90d6
-- title:
--   Correction (A) — nested rational intervals given by a rule have a computable common point
-- statement:
--   If a rule (a computable function of an integral variable) associates with each positive integer $n$ two rationals $a_n,b_n$ satisfying $a_n\le a_{n+1}<b_{n+1}\le b_n$ and $b_n-a_n<2^{-n}$, then there is a computable number $\alpha$ with $a_n\le\alpha\le b_n$ for each $n$.
--
--   Differences from the source:
--   - reading: 'give a rule which associates with each positive integer n two rationals aₙ, bₙ' (Correction, p. 545) → a computable ρ : ℕ → ℕ (first definition) with (aₙ, bₙ) decoded from ρ(n) by Nat.unpair and a fixed enumeration of ℚ; the conditions for n ≥ 1; reason: 'rule' = computable function, as in §8 ('general process' = machine)
--   - reading: γ(α, n): the number of 1s between the n-th and (n+1)-th 0 of α, for n an integer → gammaFn, n = 0, 1, 2, …, the '0-th 0' being the start of α; reason: the paper does not say where n starts; with this convention every φ : ℕ → ℕ arises
--   - encoding: computable number (§2): differs by an integer from the number computed by a circle-free machine → ComputableNumber x: x = z + Σ sₖ2^{-(k+1)} with z ∈ ℤ and s computed by a circle-free standard-form machine on the ℕ-indexed tape; reason: the tape convention changes no computable sequence (each tape is simulated on the other)
-- source:
--   Turing, Proc. London Math. Soc. (2) 43, Correction (A): nested rational intervals given by a rule determine a computable number, p. 545

import Mathlib
import Definitions.hex_56.hex_bb.Def_Turing1936_Analysis

/-!
# Turing (1936/37): `Turing1936.correction_A`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- Correction (A) (Proc. LMS (2) 43, p. 545): if a rule (a computable function `ρ` of an integral
variable, coding pairs of rationals) associates with each positive integer `n` two rationals
`aₙ`, `bₙ` with `aₙ ≤ aₙ₊₁ < bₙ₊₁ ≤ bₙ` and `bₙ − aₙ < 2⁻ⁿ`, then there is a computable number
`α` with `aₙ ≤ α ≤ bₙ` for each `n`. -/
theorem correction_A (ρ : ℕ → ℕ) (hρ : CompFn ρ) (hnest : IsNestedRule ρ) :
    ∃ α : ℝ, ComputableNumber α ∧
      ∀ n : ℕ, 1 ≤ n → (ruleA ρ n : ℝ) ≤ α ∧ α ≤ (ruleB ρ n : ℝ) := by sorry

end Turing1936

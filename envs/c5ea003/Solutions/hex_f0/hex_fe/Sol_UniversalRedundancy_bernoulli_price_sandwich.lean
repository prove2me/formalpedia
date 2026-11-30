-- Prove2me | solution 1 for UniversalRedundancy.bernoulli_price_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-13T03:18:00.808209+00:00
-- url     : https://prove2.me/submissions/dfe324aa-b7bf-4e20-9f51-f7df5e23089f

-- Sol generated from MachineLearning/UniversalRedundancy/Bernoulli.lean
import Mathlib
import Definitions.hex_65.hex_d5.Def_MachineLearning_UniversalRedundancy_Bernoulli
import Definitions.hex_11.hex_c6.Def_MachineLearning_UniversalRedundancy_Core
import Definitions.hex_2a.hex_45.Def_MachineLearning_UniversalRedundancy_Types
import Theorems.hex_31.hex_aa.Thm_UniversalRedundancy_SourceClass_shtarkovSum_pos
import Theorems.hex_65.hex_0f.Thm_UniversalRedundancy_bernoulli_price_lower_bits
import Theorems.hex_20.hex_18.Thm_UniversalRedundancy_shtarkovSum_bernoulli_le
/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# The Price of Universality V: the Rissanen `½ log n` lower bound

The falsifiability gate of the research thread: the upper bounds of
`UniversalRedundancy.Types` must be matched by a lower bound of the *known
minimax rate*.  For a `d`-parameter smooth class the classical rate is
`(d/2) log₂ n`.  Here we prove it, with explicit constants and no asymptotics,
for the one-parameter case `d = 1`: the memoryless binary (Bernoulli) class.

## Central Idea

By Part I the minimax redundancy is `log₂ Cₛ` with `Cₛ = ∑ₓ sup_θ p_θ x`.  For
the Bernoulli class the maximum likelihood of a string with `k` ones is
`(k/n)^k ((n-k)/n)^{n-k}`, and strings of the same *type* form a fibre of size
`C(n,k)`.  Two-sided Stirling bounds — Mathlib's `√(2πn)(n/e)^n ≤ n!` and the
antitonicity of the Stirling sequence, which gives `n! ≤ e √n (n/e)^n` — turn
each fibre contribution into

`C(n,k) (k/n)^k ((n-k)/n)^{n-k} ≥ √(2πn) / (e² √k √(n-k)) ≥ 1/(2√n)`,

and summing the `n-1` interior types gives `Cₛ ≥ (n-1)/(2√n) ≥ √n / 4`.

Hence the price of universality for the binary memoryless class is at least
`½ log₂ n − 2` bits — the Rissanen rate `(d/2) log₂ n` with `d = 1` — while
Part II gives the upper bound `2 log₂ (n+1)`.  Universality is therefore *not*
free, but it is only logarithmically expensive.

## Main Results

* `factorial_le_stirling_upper` — `m! ≤ e √m (m/e)^m` for `m ≥ 1`
* `type_term_lower` — every interior type contributes at least `1/(2√n)`
* `card_ones_fiber` — the type fibre `{x : Fin n → Bool | #ones = k}` has
  `C(n,k)` elements
* `sqrt_le_shtarkovSum_bernoulli` — `√n / 4 ≤ Cₛ` for the binary memoryless
  class, `n ≥ 2`
* `bernoulli_price_lower_bits` — every Kraft-compliant code pays at least
  `½ log₂ n − 2` bits of redundancy on some message against some Bernoulli
  source: the Rissanen rate is unavoidable
* `bernoulli_price_sandwich` — the two-sided statement
  `½ log₂ n − 2 ≤ log₂ Cₛ ≤ 2 log₂ (n+1)`

## Application Keywords

Rissanen redundancy, Stirling bounds, method of types, minimax lower bound,
Bernoulli class, universal coding
-/


open Finset Real

open UniversalRedundancy

/-! ## Two-sided Stirling bounds -/




/-! ## Types of binary strings -/





/-! ## The Bernoulli class and its Shtarkov sum -/





/-! ## Matching upper bound and the sandwich -/




open UniversalRedundancy in
theorem solution(n : ℕ) (hn : 2 ≤ n) :
    (1 / 2) * logb 2 n - 2 ≤ logb 2 (iidClass Bool n).shtarkovSum ∧
      logb 2 (iidClass Bool n).shtarkovSum ≤ logb 2 ((n : ℝ) + 1) := by
  refine ⟨bernoulli_price_lower_bits n hn, ?_⟩
  exact Real.logb_le_logb_of_le (by norm_num) (iidClass Bool n).shtarkovSum_pos
    (shtarkovSum_bernoulli_le n)

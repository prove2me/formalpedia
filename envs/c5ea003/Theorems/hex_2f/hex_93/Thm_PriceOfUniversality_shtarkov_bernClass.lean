-- Prove2me | Theorems.hex_2f.hex_93.Thm_PriceOfUniversality_shtarkov_bernClass
-- name    : PriceOfUniversality.shtarkov_bernClass
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T16:24:55.91638+00:00
-- url     : https://prove2.me/theorems/2f932e37-cef1-40c6-86cc-904bbfff5588
-- title:
--   The Shtarkov sum of the class, expressed as a sum over the number of ones.
-- statement:
--   The Shtarkov sum of the class, expressed as a sum over the number of ones.
--
--   ```lean
--   theorem PriceOfUniversality.shtarkov_bernClass(n : ℕ) :
--       shtarkov (bernClass n) = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * mlik n k := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/UniversalRedundancyBernoulli.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/UniversalRedundancyBernoulli.lean#L121

-- Thm stub generated from Novelty/UniversalRedundancyBernoulli.lean
import Mathlib
import Definitions.hex_26.hex_92.Def_Novelty_BinomialConcentration
import Definitions.hex_48.hex_bc.Def_Novelty_UniversalRedundancyBernoulli
import Definitions.hex_d7.hex_32.Def_Novelty_UniversalRedundancyShtarkov
/-
# The price of universality, IV: a Rissanen-style `(1/2) log₂ n` lower bound

We instantiate the exact minimax theory of `UniversalRedundancyShtarkov` on the
class of **memoryless binary sources of block length `n`**: messages are binary
strings of length `n` (encoded as subsets of `Fin n`), and the source with
parameter `t` gives the string `s` probability `t ^ #s * (1 - t) ^ (n - #s)`.
The class is indexed by the maximum-likelihood grid `t = j / n`, `j = 0, …, n`
(the standard parametrisation for normalised maximum likelihood: `j/n` is exactly
the MLE of a string with `j` ones).

The main theorem, `bernoulli_regret_ge_half_logb`, states that **every** code for
length-`n` binary strings suffers, on some string, a regret of at least

  `(1/2) · log₂ n − 2`  bits

against the best member of the class.  This reproduces Rissanen's `(k/2) log n`
minimax redundancy rate for a `k = 1`-parameter family, with explicit constants
and no asymptotics.

The proof is the classical "counting distinguishable sources" argument made
quantitative:

* the Shtarkov sum dominates `∑ᵢ Pθᵢ(Kᵢ)` for any disjoint family of index sets;
* Chebyshev's inequality (`binw_concentration`) shows that a binomial source
  with mean `c` puts mass `≥ 3/4` on the window of half-width `d ≈ √n` around `c`;
* there are `≈ √n / 2` such windows inside `[0, n]`, so the Shtarkov sum is
  `≥ √n / 4`, i.e. the class contains `≈ √n` mutually distinguishable sources.
-/

open PriceOfUniversality

open Finset Real

/-! ## The class of memoryless binary sources -/









/-! ## The Shtarkov sum of the class -/

theorem PriceOfUniversality.shtarkov_bernClass(n : ℕ) :
    shtarkov (bernClass n) = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * mlik n k := by sorry

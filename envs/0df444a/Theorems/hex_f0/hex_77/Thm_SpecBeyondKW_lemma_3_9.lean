-- Prove2me | Theorems.hex_f0.hex_77.Thm_SpecBeyondKW_lemma_3_9
-- name    : SpecBeyondKW.lemma_3_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:26:40.150716+00:00
-- url     : https://prove2.me/theorems/f0772697-d3d0-5075-b936-3020d1ad7f94
-- title:
--   Lemma 3.9 — variance of the binomial falling factorial
-- statement:
--   Let $x\sim\mathrm{Binom}(n,p)$. Then $\mathrm{Var}[x^{\downarrow k}]\le2^k\,k!\,(n^kp^k+n^{2k-1}p^{2k-1})$.
--
--   Differences from the source:
--   - encoding: x ∼ Binom(n, p) and E[·] → explicit sum over x = 0..n with weights binom(n,x) pˣ(1−p)^{n−x}, 0 ≤ p ≤ 1; reason: the expectation of the binomial distribution written out
--   - encoding: exponent 2k − 1 → integer exponent (zpow), Var written as Σ w(x)(x^{↓k} − E x^{↓k})²; reason: keeps k = 0 with the printed exponent −1 instead of a truncated natural-number subtraction
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Lemma 3.9, p. 19 (PDF 19)

import Mathlib

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

/-- **Lemma 3.9**, arXiv:2607.27117v1, p. 19. If `x ∼ Binom(n, p)` then
`Var[x^{↓k}] ≤ 2ᵏ · k! · (nᵏ pᵏ + n^{2k−1} p^{2k−1})`. The variance is
`E[(x^{↓k} − E[x^{↓k}])²]` over the binomial probabilities; the exponent `2k − 1` is an integer
(`zpow`), so `k = 0` is included with the paper's `n⁻¹p⁻¹`. -/
theorem lemma_3_9 (n k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let w : ℕ → ℝ := fun x => (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x)
    let mean : ℝ := ∑ x ∈ Finset.range (n + 1), w x * (x.descFactorial k : ℝ)
    ∑ x ∈ Finset.range (n + 1), w x * ((x.descFactorial k : ℝ) - mean) ^ 2 ≤
      2 ^ k * (k.factorial : ℝ) *
        ((n : ℝ) ^ k * p ^ k + (n : ℝ) ^ (2 * (k : ℤ) - 1) * p ^ (2 * (k : ℤ) - 1)) := by sorry

end SpecBeyondKW

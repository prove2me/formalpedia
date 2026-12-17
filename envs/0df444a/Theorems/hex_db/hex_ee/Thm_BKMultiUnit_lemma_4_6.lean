-- Prove2me | Theorems.hex_db.hex_ee.Thm_BKMultiUnit_lemma_4_6
-- name    : BKMultiUnit.lemma_4_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:19:05.429077+00:00
-- url     : https://prove2.me/theorems/dbee7a6a-7828-5268-82b5-4ec09368dee6
-- title:
--   Lemma 4.6 — single crossing of (n+k)·η_{m:n+k−1} and Γ·n·η_{m:n−1} (corrected: second clause at q = 1 outside two parameter families)
-- statement:
--   **Lemma 4.6 (Single-crossing property).** For all $m,n,k\in\mathbb N$ with $1\le m\le n$ and every $\Gamma\in(0,1]$ there is a threshold $q^\dagger\in[0,1]$ with
--   $$(n+k)\,\eta_{m:n+k-1}(q)\ \ge\ \Gamma\, n\,\eta_{m:n-1}(q)\quad\text{for all }q\in[0,q^\dagger],$$
--   $$(n+k)\,\eta_{m:n+k-1}(q)\ \le\ \Gamma\, n\,\eta_{m:n-1}(q)\quad\text{for all }q\in[q^\dagger,1],$$
--   except at the endpoint $q=1$ when $k=0,\ n=m+1,\ \Gamma<1$ or when $k=1,\ n=m$ (where it fails as printed).
--   Here $\eta_{m:N}(q)=N\binom{N-1}{m-1}(1-q)^{N-m}q^{m-1}$, which is $0$ when $m>N$.
--
--   Differences from the source:
--   - correction: second inequality for all q ∈ [q†, 1] → second inequality for all q ∈ [q†, 1] except q = 1 when (k = 0, n = m + 1, Γ < 1) or (k = 1, n = m); reason: false as printed at the endpoint q = 1, which lies in [q†, 1] for every q†: n = 2, m = 1, k = 0, Γ = 1/2 gives 2·η_{1:1}(1) = 2 > 1 = Γ·2·η_{1:1}(1); m = n = 1, k = 1 gives 2·η_{1:1}(1) = 2 > 0 = Γ·η_{1:0}(1). At q = 1 the left side (n+k)η_{m:n+k−1}(1) is nonzero only if n+k−1 = m and the right side only if n−1 = m, so the endpoint fails exactly when k = 0, n = m+1, Γ < 1 or k = 1, n = m. The proof's sign analysis is on (0,1) ("there exists at most one quantile q† ∈ (0,1)"); a single point does not affect the integrals of Proposition 4.1. Excluded cases: the point q = 1 in those two families only
--   - reading: "Given any m, n, k ∈ ℕ (m ≤ n)", Γ not quantified in the lemma → 1 ≤ m ≤ n, k ∈ ℕ (k = 0 allowed), and ∀ Γ ∈ (0, 1]; reason: Γ is the target ratio of Proposition 4.1, where the lemma is applied with Γ ∈ (0,1]; η_{0:N} is undefined
--   - reading: η_{m:n−1} at m = n (the proof of Lemma 4.4 sets it to δ_1) → the density formula, which is 0 at m = n (binomial C(n−2, n−1) = 0); reason: the lemma compares densities pointwise, where the Dirac reading has no value; the proof's own displayed formula (n−1)·C(n−2, m−1)·… gives 0
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Lemma 4.6, p. 20

import Mathlib
import Definitions.hex_26.hex_d3.Def_BKMultiUnit_orderStatDensity

namespace BKMultiUnit

/-- **Lemma 4.6** (Single-crossing property; Babaioff, Feng and Luo, arXiv:2602.11959v1, Lemma 4.6,
p. 20 (PDF p. 20)). Given any `m, n, k ∈ ℕ` (`m ≤ n`) [and `Γ ∈ (0, 1]`], there exists a threshold
quantile `q† ∈ [0, 1]` such that `(n + k) · η_{m:n+k−1}(q) ≥ Γ · n · η_{m:n−1}(q)` for all
`q ∈ [0, q†]` and `(n + k) · η_{m:n+k−1}(q) ≤ Γ · n · η_{m:n−1}(q)` for all `q ∈ [q†, 1]`.

Formalization Note. `η` is the density formula `orderStatDensity` (binomial convention: `η_{n:n−1} = 0`
when `m = n`). `Γ ∈ (0, 1]` is the target ratio of Proposition 4.1, left free in the lemma; `1 ≤ m`.
The second inequality is stated on `[q†, 1]` except at the endpoint `q = 1` in the two parameter
families where it fails there as printed (`q = 1` lies in `[q†, 1]` for every `q†`):
`k = 0, n = m + 1, Γ < 1` (e.g. `n = 2, m = 1, Γ = 1/2`: `2 · η_{1:1}(1) = 2 > 1 = Γ · 2 · η_{1:1}(1)`) and
`k = 1, n = m` (e.g. `m = n = 1`: `2 · η_{1:1}(1) = 2 > 0 = η_{1:0}(1)`). These are exactly the cases in
which `(n + k) η_{m:n+k−1}(1) > Γ n η_{m:n−1}(1)`; every other instance of the printed claim is kept.
A single point does not affect any integral in which the lemma is used. -/
theorem lemma_4_6 (m n k : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (Γ : ℝ) (hΓ : Γ ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ qd ∈ Set.Icc (0 : ℝ) 1,
      (∀ q ∈ Set.Icc 0 qd,
        Γ * n * orderStatDensity m (n - 1) q ≤ ((n + k : ℕ) : ℝ) * orderStatDensity m (n + k - 1) q) ∧
      (∀ q ∈ Set.Icc qd 1,
        (q = 1 → ¬ (k = 0 ∧ n = m + 1 ∧ Γ < 1) ∧ ¬ (k = 1 ∧ n = m)) →
        ((n + k : ℕ) : ℝ) * orderStatDensity m (n + k - 1) q ≤ Γ * n * orderStatDensity m (n - 1) q) := by sorry

end BKMultiUnit

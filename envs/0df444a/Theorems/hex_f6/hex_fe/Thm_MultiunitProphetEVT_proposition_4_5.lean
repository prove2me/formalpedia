-- Prove2me | Theorems.hex_f6.hex_fe.Thm_MultiunitProphetEVT_proposition_4_5
-- name    : MultiunitProphetEVT.proposition_4_5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:59:40.917875+00:00
-- url     : https://prove2.me/theorems/f6fe627a-c90b-5968-8a24-c8d0132438d5
-- title:
--   Proposition 4.5 — a law with $V^{dp}-V^{ce}=\Omega((n/k)^\gamma)$ whenever $k=o(n)$ (corrected: non-degenerate extreme value condition)
-- statement:
--   For every $\gamma\in(0,1)$ there is a continuous probability distribution $F$ over $\mathbb R_+$ in $D_\gamma$ such that for every sequence $k=k(n)\ge1$ with $k(n)/n\to0$ there is $C>0$ with
--   $$V^{dp}(n,k(n))-V^{ce}(n,k(n))\ge C\Big(\frac n{k(n)}\Big)^\gamma\qquad\text{for all large }n,$$
--   i.e. $V^{dp}(n,k)-V^{ce}(n,k)=\Omega((n/k)^\gamma)$ whenever $k=o(n)$.
--
--   Differences from the source:
--   - correction: F satisfies the extreme value condition (Definition 2.1: (M_n − b_n)/a_n converges in distribution) with index γ → InD μ (evdCDF γ): a_n > 0 and F^n(a_n x + b_n) → G_γ(x) for every x; reason: Definition 2.1 as printed omits non-degeneracy and a_n > 0, so every F satisfies it (b_n = 0, a_n → ∞ gives the limit δ_0) and 'the extreme value index γ' is undefined; the paper's own eqs. (2)–(3) and the class D_γ (PDF 5) fix the intended reading; no law with a non-degenerate limit is excluded (the location-scale family is absorbed into a_n, b_n)
--   - reading: a probability distribution F satisfying the extreme value condition with index γ → a probability measure on ℝ with μ(−∞,0) = 0, continuous cdf, in D_γ; reason: the CE recursion is defined under Section 4's standing assumptions (F over R+, continuous, p. 6 and p. 8); the paper's witness (Pareto F̄(x) = x^{−1/γ}, x ≥ 1, PDF 31) has them
--   - encoding: V^dp − V^ce = Ω((n/k)^γ) whenever k = o(n) → for every k(n) ≥ 1 with k(n)/n → 0, ∃ C > 0, eventually V^dp − V^ce ≥ C (n/k(n))^γ; reason: the standard reading of Ω along every admissible sequence
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Proposition 4.5, p. 9 (PDF 9)

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_62.hex_cf.Def_MultiunitProphetEVT_DPValue
import Definitions.hex_69.hex_ab.Def_MultiunitProphetEVT_CEValue

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

/-- **Proposition 4.5** (Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value
Asymptotics, arXiv:2602.18756v2, Proposition 4.5, p. 9 (PDF 9)). Given any `γ ∈ (0, 1)`, there
exists a probability distribution `F` satisfying the extreme value condition with index `γ` for
which `V^dp(n, k) − V^ce(n, k) = Ω((n/k)^γ)` whenever `k = o(n)` as `n → ∞`.

**Formalization Note.**
* The distribution lives in the paper's CE setting: a probability measure on `ℝ₊`
  (`μ(−∞, 0) = 0`), continuous (Section 4, p. 8), in `D_γ` (finite mean follows from `γ < 1`).
  The paper's proof uses the Pareto law `F̄(x) = x^{−1/γ}`, `x ≥ 1`, which has all of these.
* `k = o(n)` is a sequence `k(n) ≥ 1` with `k(n)/n → 0`; `Ω((n/k)^γ)` is: some `C > 0` with
  `V^dp(n, k(n)) − V^ce(n, k(n)) ≥ C (n/k(n))^γ` for all large `n`. `C` may depend on the
  sequence. `k(n) ≤ n` eventually follows from `k(n)/n → 0`. -/
theorem proposition_4_5 (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Iio 0) = 0 ∧
      Continuous (fun x : ℝ => cdf μ x) ∧ BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ) ∧
      ∀ kseq : ℕ → ℕ, (∀ n : ℕ, 1 ≤ kseq n) →
        Tendsto (fun n : ℕ => (kseq n : ℝ) / n) atTop (nhds 0) →
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
          C * ((n : ℝ) / kseq n) ^ γ ≤ dpVal μ n (kseq n) - ceVal μ n (kseq n) := by sorry

end MultiunitProphetEVT

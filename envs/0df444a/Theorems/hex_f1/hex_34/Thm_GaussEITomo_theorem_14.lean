-- Prove2me | Theorems.hex_f1.hex_34.Thm_GaussEITomo_theorem_14
-- name    : GaussEITomo.theorem_14
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-08T05:01:10.361409+00:00
-- url     : https://prove2.me/theorems/f134f51c-9e4e-5b07-8292-603b58b5c0c1
-- title:
--   Theorem 14 — adaptive tomography with $kN_h+N_t$ copies, trace distance $\le\varepsilon$ w.p. $\ge1-\delta$ (corrected: $k=0$ when $\|V^{-1}\|_\infty\le2$)
-- statement:
--   Let $\varepsilon,\delta\in(0,1)$, $n\ge1$, and let $\rho(V,m)$ be an unknown $n$-mode Gaussian state. Let $k=\lceil\log_2\log_2\|V^{-1}\|_\infty\rceil$ (and $k=0$ when $\|V^{-1}\|_\infty\le2$), $N_h(n,\delta)=80(\sqrt{2n}+\sqrt{2\log(2/\delta)})^2$ and $N_t(n,\varepsilon,\delta)=\big(\frac{21.5}{\varepsilon}n(\sqrt{2n}+\sqrt{2\log(2/\delta)})\big)^2$.
--
--   1. (S126) Algorithm 2 with $k$ adaptive heterodyne unsqueezing rounds of at least $N_h(n,\delta/(2(k+1)))$ copies each and a final heterodyne tomography stage of at least $N_t(n,\varepsilon,\delta/2)$ copies, with any choice of Williamson decompositions, outputs $(\hat m,\hat V)$ such that, with probability at least $1-\delta$, $\hat V$ is a valid covariance matrix and $\frac12\|\rho(\hat V,\hat m)-\rho(V,m)\|_1\le\varepsilon$.
--   2. (S125) $k\,N_h(n,\frac{\delta}{2(k+1)})+N_t(n,\varepsilon,\frac\delta2)=O\big((n+\log\log\log\|V^{-1}\|_\infty)\log\log\|V^{-1}\|_\infty+n^3/\varepsilon^2\big)$: for every $\delta\in(0,1)$ there is $C>0$ such that for all $n\ge1$, $\varepsilon\in(0,1)$ and valid $V$ the count is at most $C\big((n+\log\log\log a)\log\log a+n^3/\varepsilon^2\big)$ with $a=\max(\|V^{-1}\|_\infty,16)$.
--   3. In the regime $n\gtrsim\log\log\|V^{-1}\|_\infty$ the count is $O(n^3/\varepsilon^2)$: for every $\delta\in(0,1)$ and $c>0$ there is $C>0$ such that $\log\log a\le cn$ implies count $\le Cn^3/\varepsilon^2$.
--
--   Differences from the source:
--   - correction: $k:=\lceil\log_2(\log_2\|V^{-1}\|_\infty)\rceil$ (S122) → $k=\max(0,\lceil\log_2\log_2\|V^{-1}\|_\infty\rceil)$, i.e. $k=0$ when $\|V^{-1}\|_\infty\le2$; reason: boundary convention: $\|V^{-1}\|_\infty\ge1$ always, the printed $k$ is undefined at $\|V^{-1}\|_\infty=1$ and negative below $2$; Algorithm 2 runs $k$ rounds (for $i\in[k]$, p. 4), so a negative count is meaningless and $k=0$ is plain heterodyne tomography, which the proof's final stage covers since then $\|V^{-1}\|_\infty\le2$; no instance is excluded
--   - reading: "$N_{\rm tot}\ge kN_h(n,\frac\delta{2(k+1)})+N_t(n,\varepsilon,\frac\delta2)$ copies are enough" → each of the $k$ rounds uses an integer number $N_h'\ge N_h(n,\frac\delta{2(k+1)})$ of copies and the final stage $N_t'\ge N_t(n,\varepsilon,\frac\delta2)$; reason: Algorithm 2 allocates $N_h$ copies per round and $N_t$ to the final stage; $N_h$, $N_t$ are real numbers
--   - reading: heterodyne tomography of $U_{\hat S}\rho U_{\hat S}^\dagger$ in each round → outcomes that, given the earlier rounds, are i.i.d. $N(\hat Sm,(\hat SV\hat S^{\mathsf T}+\mathbb 1)/2)$, realised from independent standard Gaussian noise (`alg2Output`, `alg2NoiseLaw`); reason: $U_{\hat S}\rho(V,m)U_{\hat S}^\dagger=\rho(\hat SV\hat S^{\mathsf T},\hat Sm)$ (p. 14) and heterodyne outcomes of $\rho(W,t)$ are $N(t,(W+\mathbb 1)/2)$ (S26); the theorem concerns only the outcome laws
--   - reading: $(\hat D_i,\hat S_i)\leftarrow$ Williamson$(\hat V)$ → an arbitrary Williamson-choice function $W$ ($W(M)$ is the symplectic factor of a Williamson decomposition of every symmetric positive definite $M$); reason: the algorithm does not fix the decomposition; the claim holds for every choice
--   - encoding: the Gaussian state $\rho(\hat V,\hat m)$ → every density operator with characteristic-function moments $(\hat m,\hat V)$ (`GaussianAt`); the event also contains validity of $\hat V$; reason: $\rho(\hat V,\hat m)$ exists and is unique exactly when $\hat V$ is a valid covariance matrix (p. 13); the paper's "valid estimate"
--   - encoding: "with probability at least $1-\delta$, P holds" → a measurable event of probability at least $1-\delta$ on which P holds (`WithProbAtLeast`); reason: the inner-measure form; it never uses the outer measure of a non-measurable set
--   - encoding: $O\big((n+\log\log\log\|V^{-1}\|_\infty)\log\log\|V^{-1}\|_\infty+n^3/\varepsilon^2\big)$ for fixed $\delta$, and $O(n^3/\varepsilon^2)$ for $n\gtrsim\log\log\|V^{-1}\|_\infty$ → $\forall\delta\,\exists C$ explicit inequalities with $a=\max(\|V^{-1}\|_\infty,16)$; the regime as $\log\log a\le cn$ for an arbitrary $c>0$; reason: the max only keeps the iterated logarithms positive (for $\|V^{-1}\|_\infty<16$ the count is $O(n+n^3/\varepsilon^2)$); $\gtrsim$ means up to a constant factor
-- source:
--   Bittel, Mele, Eisert, Mele, Energy-independent tomography of Gaussian states, arXiv:2508.14979v2, Theorem 14, pp. 27-28, Eqs. (S122)-(S126); Algorithm 2, p. 4

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_a1.hex_37.Def_AgnGaussTomo_opNorm
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_97.hex_52.Def_GaussEITomo_Sampling
import Definitions.hex_54.hex_a2.Def_GaussEITomo_Algorithm2

open MeasureTheory
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)

namespace GaussEITomo

/-- **Theorem 14 (quasi-energy-independent Gaussian state tomography).** arXiv:2508.14979v2,
Theorem 14, pp. 27-28, Eqs. (S122)-(S126), with Algorithm 2, p. 4.

Let `ε, δ ∈ (0, 1)` and let `ρ(V, m)` be an unknown `n`-mode Gaussian state. Let
`k = ⌈log₂ log₂ ‖V⁻¹‖∞⌉` (`0` when `‖V⁻¹‖∞ ≤ 2`), `N_h(n, δ) = 80(√(2n) + √(2 log(2/δ)))²`,
`N_t(n, ε, δ) = ((21.5/ε) n (√(2n) + √(2 log(2/δ))))²`.
1. (S126) Algorithm 2 with `k` unsqueezing rounds of `N_h′ ≥ N_h(n, δ/(2(k+1)))` heterodyne copies
   each and a final heterodyne stage of `N_t′ ≥ N_t(n, ε, δ/2)` copies (so `k·N_h + N_t` copies in
   all), with any choice of Williamson decompositions, outputs `(m̂, V̂)` such that, with
   probability at least `1 − δ`, `V̂` is a valid covariance matrix and
   `½‖ρ(V̂, m̂) − ρ(V, m)‖₁ ≤ ε`.
2. (S125) `k·N_h(n, δ/(2(k+1))) + N_t(n, ε, δ/2) = O((n + log log log ‖V⁻¹‖∞) log log ‖V⁻¹‖∞ + n³/ε²)`:
   for every `δ ∈ (0, 1)` there is `C > 0` such that for all `n ≥ 1`, `ε ∈ (0, 1)` and valid `V`
   the count is at most `C((n + log log log a) log log a + n³/ε²)`, `a = max(‖V⁻¹‖∞, 16)`.
3. In the regime `n ≳ log log ‖V⁻¹‖∞` the count is `O(n³/ε²)`: for every `δ ∈ (0, 1)` and `c > 0`
   there is `C > 0` with count `≤ C n³/ε²` whenever `log log a ≤ c n`.

**Formalization Note.** The protocol is modelled by its outcome laws (`alg2Output`, driven by the
standard Gaussian noise `alg2NoiseLaw`): given the earlier rounds, the round outcomes are i.i.d.
`N(Ŝm, (ŜVŜᵀ + 𝟙)/2)`, the heterodyne law (S26) of `U_Ŝ ρ U_Ŝ† = ρ(ŜVŜᵀ, Ŝm)`. `W` is the
Williamson choice: `W V̂` is the symplectic factor of a Williamson decomposition of every symmetric
positive definite `V̂`. `k` is computed from the true `V`, as printed. `ρ(V̂, m̂)` is any density
operator with the output moments. In clauses 2-3, `a = max(‖V⁻¹‖∞, 16)` only keeps the iterated
logarithms positive. -/
theorem theorem_14 :
    (∀ (n : ℕ), 1 ≤ n → ∀ (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ < 1 →
      ∀ (ρ : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ)
      (V : OscillatorCovariance (Fin n)), GaussianAt ρ.coefficients m V →
      ∀ (W : OscillatorCovariance (Fin n) → OscillatorCovariance (Fin n)),
      (∀ M : OscillatorCovariance (Fin n), M.PosDef → ∃ d : Fin n → ℝ, IsWilliamsonDecomp M (W M) d) →
      ∀ (Nh Nt : ℕ), NhBound n (δ / (2 * (kRounds V + 1))) ≤ Nh → NtBound n ε (δ / 2) ≤ Nt →
      WithProbAtLeast (alg2NoiseLaw n (kRounds V) Nh Nt) (1 - δ) (fun ω =>
        IsValidCov (alg2Output n δ (kRounds V) W V m ω).2 ∧
        ∀ σ : State (Occupation (Fin n)),
          GaussianAt σ.coefficients (alg2Output n δ (kRounds V) W V m ω).1
            (alg2Output n δ (kRounds V) W V m ω).2 →
          BosonicLearn.traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε)) ∧
    (∀ (δ : ℝ), 0 < δ → δ < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 < ε → ε < 1 → ∀ (V : OscillatorCovariance (Fin n)),
      IsValidCov V →
      (kRounds V : ℝ) * NhBound n (δ / (2 * (kRounds V + 1))) + NtBound n ε (δ / 2) ≤
        C * ((n + Real.log (Real.log (Real.log (max (AgnGaussTomo.opNorm V⁻¹) 16)))) *
            Real.log (Real.log (max (AgnGaussTomo.opNorm V⁻¹) 16)) + n ^ 3 / ε ^ 2)) ∧
    (∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ (c : ℝ), 0 < c → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 < ε → ε < 1 → ∀ (V : OscillatorCovariance (Fin n)),
      IsValidCov V → Real.log (Real.log (max (AgnGaussTomo.opNorm V⁻¹) 16)) ≤ c * n →
      (kRounds V : ℝ) * NhBound n (δ / (2 * (kRounds V + 1))) + NtBound n ε (δ / 2) ≤
        C * n ^ 3 / ε ^ 2) := by sorry

end GaussEITomo

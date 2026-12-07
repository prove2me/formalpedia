-- Prove2me | Theorems.hex_fb.hex_e2.Thm_UFThreshold_theorem_4
-- name    : UFThreshold.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T10:10:12.165346+00:00
-- url     : https://prove2.me/theorems/fbe2a71d-810c-5791-93a6-ac119bfc0d5e
-- title:
--   Theorem 4 — quasi-polylogarithmic average runtime of parallel UF decoders (corrected: detector indexing, final-readout detectors)
-- statement:
--   For the $[[n=d^2,1,d]]$ rotated surface code memory experiment with the syndrome extraction circuit of Supplementary Information S1 under the circuit-level local stochastic Pauli error model, there is a threshold $p_{\mathrm{th}}>0$ with the following property. For every physical error rate $0\le p<p_{\mathrm{th}}$ and every polynomial $P$ with nonnegative coefficients there are constants $C$ and $d_0$ such that for every $d\ge d_0$ and every local stochastic Pauli error distribution of rate $p$,
--
--   $$
--   \mathbb E\big[P(T+S)\big]\le\exp\big[C\log\log n\cdot\log\log\log n\big],\qquad n=d^2, \tag{2}
--   $$
--
--   where $T$ is the number of UF growth steps until all clusters are valid, $S$ is the largest number of vertices of a final UF cluster, and the expectation is over the error configurations of the $O(d^3)$-sized decoding window.
--
--   A parallel implementation whose cost is polynomial in the growth time and in the size of the clusters it processes therefore has quasi-polylogarithmic average runtime in $n$.
--
--   Differences from the source:
--   - reading: 'the average parallel runtime of the UF decoder', for any implementation processing each extended cluster of diameter O(d_k) in time O(poly(d_k)) → E[P(T + S)] for every polynomial P with nonnegative coefficients, T = growth steps until all clusters are valid, S = largest number of vertices of a final UF cluster; reason: a parallel implementation's runtime is bounded by a polynomial in the growth time and the cluster size (pp. 4-5); quantifying over all P covers every such implementation
--   - reading: exp[O(log log n · log log log n)] below the threshold → ∃ p_th > 0 ∀ p ∈ [0, p_th) ∀ P ∃ C, d₀ ∀ d ≥ d₀ ∀ distributions of rate p; reason: the O-constant of the proof depends on p and P (k̄ in (54) depends on p); d₀ makes log log log n defined
--   - reading: 'the circuit-level local stochastic error model' with rate p → every distribution of fault configurations with P[F ⊇ S] ≤ p^{|S|} for every finite set S of locations; the bound holds for all of them; reason: the model is a class of distributions (p. 2-3); locations include every gate and every idle qubit-step
--   - reading: 'the O(d^3)-sized decoding window' → the S1 memory experiment of Theorem 3 (d rounds, final readout), every d ≥ d₀; reason: same window as Theorem 3
--   - correction: detectors (S12): m̂_{f,i} := m_{f,0} if i = 0, m_{f,i−1} + m_{f,i} if i > 0, i ∈ [d] = {1,…,d}; no detector from the final readout → first-round detector m̂_{f,1} = m_{f,1}, and for every Z face a final-readout detector (parity of the face's final data outcomes) ⊕ m_{f,d}; reason: index typo (i ∈ [d] never equals 0); the memory experiment measures all data qubits at the end (p. 2), and without the final detectors a single data X error after round d flips the logical outcome undetected, so p_L ≥ Ω(p)
--   - encoding: data qubits (x, y) ∈ {1,…,d}^2, faces (S2) for odd d → data qubits {0,…,d−1}^2, faces by the rotated rule (corner (x,y) ∈ {−1,…,d−1}^2, X iff x+y odd), all d; reason: (S2) and (S5) use 0-based coordinates (digons D_y(0,2i), r_f = (−1/2, 2i+1/2)); for odd d the rule gives exactly (S2)-(S4), and the paper extends all arguments to even d (p. 15)
--   - encoding: average over error configurations → Σ_c μ(c)·P(T+S) in ℝ≥0∞ with T + S = ∞ if the growth never stops; natural log; reason: Lean convention; a non-terminating run only increases the left side
-- source:
--   Yoshida, Lake, Yamasaki, Proof of a finite threshold for the union-find decoder, arXiv:2602.20238v2, Theorem 4, p. 5

import Mathlib
import Definitions.hex_63.hex_b3.Def_UFThreshold_DetectorGraph

open scoped NNReal

namespace UFThreshold

/-- Theorem 4 (arXiv:2602.20238v2, p. 5), quasi-polylogarithmic average runtime of parallel UF
decoders: there is `p_th > 0` such that for every `0 ≤ p < p_th` and every polynomial cost bound
`P` (nonnegative coefficients) in `T + S` (growth steps plus largest final cluster size) there are
`C` and `d₀` with `E[P(T + S)] ≤ exp(C · log log n · log log log n)`, `n = d²`, for every `d ≥ d₀`
and every circuit-level local stochastic Pauli error model of rate `p` (2). -/
theorem theorem_4 :
    ∃ pth : ℝ, 0 < pth ∧ ∀ p : ℝ, 0 ≤ p → p < pth → ∀ P : Polynomial ℝ≥0,
      ∃ (C : ℝ) (d₀ : ℕ), ∀ d : ℕ, d₀ ≤ d → ∀ μ : PMF (Config d), IsLocalStochastic μ p →
        ufAverageRuntime μ P ≤
          ENNReal.ofReal (Real.exp (C * Real.log (Real.log ((d : ℝ) ^ 2)) *
            Real.log (Real.log (Real.log ((d : ℝ) ^ 2))))) := by sorry

end UFThreshold

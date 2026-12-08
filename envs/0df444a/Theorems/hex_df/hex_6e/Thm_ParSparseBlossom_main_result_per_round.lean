-- Prove2me | Theorems.hex_df.hex_6e.Thm_ParSparseBlossom_main_result_per_round
-- name    : ParSparseBlossom.main_result_per_round
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:27:42.841244+00:00
-- url     : https://prove2.me/theorems/df6e4f95-d222-5555-9b5c-fd8e493aac53
-- title:
--   Main result (Eq. (7)) — average parallel runtime per round $d^{-1+o(1)}=o(1)$ for a $d$-round window
-- statement:
--   For every $\xi\ge1$ and weight bound $W\ge2$ there is $p_{th}>0$ such that for every $0\le p<p_{th}$ and all cost polynomials $P,Q$ with nonnegative coefficients, on a decoding window of $r=d$ rounds (any even weights $w:E\to\{2,\dots,W\}$, any tie-breaking rule, any law $\mu$ with $\mu(N\supseteq S)\le(\xi p)^{|S|}$) the average parallel runtime per round of the parallel sparse-blossom decoder (parameters (S191)) satisfies
--   1. $\mathbb E_\mu[T_{P,Q}(N)]/d\le d^{-1+\varepsilon}$ for every $\varepsilon>0$ and all sufficiently large $d$ (it is $d^{-1+o(1)}$), and
--   2. $\mathbb E_\mu[T_{P,Q}(N)]/d\le\delta$ for every $\delta>0$ and all sufficiently large $d$ (it is $o(1)$).
--
--   Differences from the source:
--   - generalization: w(e) = −log q_e with q_e from the location rates (2)-(3), rescaled to even integers (p. 4) → every even weight assignment w : E → {2, 4, …, W}, independent of μ; reason: the probabilistic argument uses only (S2); the paper's weights are an instance whenever W bounds their largest scaled value
--   - reading: w_max and θ = w_max/w_min treated as constants (S220); the threshold depends on them → ∀ W ≥ 2 ∃ p_th: the threshold and the constants may depend on the bound W on the scaled weights; reason: the paper's O(·) and p_th depend on θ and w_max; excluded: weight assignments whose largest scaled weight grows with d
--   - reading: circuit-level local stochastic Pauli model (1) with rate p → every law μ of the faulty-edge set with μ(N ⊇ S) ≤ (ξp)^{|S|}, ξ ≥ 1 arbitrary (S2)-(S3); reason: the Supplementary Information states (S2)-(S3) as the standing assumption of the proofs
--   - reading: the [[d², 1, d]] rotated surface code memory window (no circuit printed) → the detector graph of ParSparseBlossom.SurfaceCode (Ref. [8]'s circuit with r rounds, X and Z edges, final-readout detectors); reason: the paper builds on Ref. [8] and prints no circuit
--   - reading: sparse blossom of Ref. [20], described informally in Sec. S1 (graph-fill regions, events (a)-(g), δ = 1) → the event-driven blossom dynamics of ParSparseBlossom.SparseBlossom: regions collide when d_V(u, v) ≤ cover(u) + cover(v), boundary hits when d_V(u, V_bd) ≤ cover(u), events (a)-(g) processed one at a time at each integer time, then outer radii +1 and inner radii −1, stop when no alternating tree remains; reason: the paper prints no formal model; this is the primal-dual model of Sec. S1 with uniform dual update δ = 1 and regions represented by their radii
--   - reading: simultaneous events are processed by the implementation in an unspecified order → every tie-breaking rule given by an injective ranking ρ of event keys (a detector pair, a detector and the boundary, an imploding node); at each time the enabled event of least rank is processed; reason: the source does not fix the order; the statement is required for every rule that depends only on the objects an event involves; rules that depend on the global history of a priority queue are not covered
--   - reading: hierarchical execution rule (pp. 10-11, 31): all active processing clusters above the stopping level run concurrently; stopped configurations are inherited, touched ones absorbed → level-sequential execution: at level k each cluster runs from fresh trees on its detection events (those not already in an inherited configuration) together with all configurations inherited from lower levels; touched configurations are absorbed into its stopped configuration; reason: concurrency of different levels changes only the runtime, which the proofs charge level by level ((S236)); detection events shared with a lower-level cluster continue from their inherited state
--   - encoding: expectation of the runtime → avg μ T = Σ_N μ(N) T(N) in [0, ∞], with T = ∞ when a run does not stop or Algorithm 1 does not terminate; reason: Lean convention; on every outcome where the decoder terminates the value is the source's
--   - reading: "average runtime … measured in the classical circuit-depth model" (p. 6, (S235)-(S240)) → for every pair of polynomials P, Q with nonnegative coefficients, T_{P,Q} = Σ_{k=1}^{K} [max_{C ∈ C_k} P(s(C) + |V(C̃)|) + P(b^V_k) Q(log(|V| + 2))]: level-k execution charged by a polynomial in its stopping time and executing-cluster size, level-k clustering by poly(b^V_k) polylog(|V|); levels summed; reason: the circuit-depth model has no formal machine; the proof bounds exactly these quantities ((S235), (S236), (S240)); quantifying over all P, Q covers every implementation whose per-level costs are polynomial in them
--   - reading: d^{-1+o(1)} = o(1) → clause 1: ∀ ε > 0 ∃ d₁ ∀ d ≥ d₁ (uniformly in w, the rule, μ): E/d ≤ d^{-1+ε}; clause 2: ∀ δ > 0 ∃ d₁ ∀ d ≥ d₁: E/d ≤ δ; reason: both clauses of (7) in one item, uniform in the weights, the tie-breaking rule and the error law
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Main result: o(1) average parallel runtime per round (Eq. (7)), p. 6

import Mathlib
import Definitions.hex_3e.hex_29.Def_ParSparseBlossom_SurfaceCode
import Definitions.hex_87.hex_76.Def_ParSparseBlossom_ParallelDecoder
import Definitions.hex_c7.hex_a1.Def_ParSparseBlossom_Parameters

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

open WGraph

/-- Main result (arXiv:2609.12262v1, Eq. (7), p. 6; abstract, p. 1), `o(1)` average parallel
runtime per round: for every `ξ ≥ 1` and weight bound `W ≥ 2` there is `p_th > 0` such that for
every `0 ≤ p < p_th` and all cost polynomials `P, Q` with nonnegative coefficients, on a decoding
window of `r = d` rounds (any even weights `w : E → {2, …, W}`, any tie-breaking rule, any law `μ`
with `P[N ⊇ S] ≤ (ξp)^{|S|}`) the expected parallel runtime per round `E_μ[T_{P,Q}]/d` of the
parallel sparse-blossom decoder (parameters (S191)) is (1) at most `d^{-1+ε}` for every `ε > 0` and
all large `d` (it is `d^{-1+o(1)}`), and (2) `o(1)`: below any `δ > 0` for all large `d`. -/
theorem main_result_per_round :
    ∀ ξ : ℝ, 1 ≤ ξ → ∀ Wb : ℕ, 2 ≤ Wb →
    ∃ pth : ℝ, 0 < pth ∧ ∀ p : ℝ, 0 ≤ p → p < pth → ∀ P Q : Polynomial ℝ≥0,
    (∀ ε : ℝ, 0 < ε → ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d →
      ∀ w : Sym2 (SVert d d) → ℝ, SurfWeights d d Wb w →
      ∀ ρ : EvKey (SVert d d) → ℕ, IsTieRule ρ →
      ∀ μ : PMF (Set (surfGraph d d).edgeSet), (surfW d d w).HasEdgeRate μ (ξ * p) →
        (surfW d d w).avg μ (fun N => (surfW d d w).parRuntime P Q ρ
          (dVasym (291 * (surfW d d w).wmax) 320) (bVasym (72 * (surfW d d w).wmax) 320)
          ((surfW d d w).syndrome N)) / (d : ℝ≥0∞) ≤
        ENNReal.ofReal ((d : ℝ) ^ (-1 + ε))) ∧
    (∀ δ : ℝ, 0 < δ → ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d →
      ∀ w : Sym2 (SVert d d) → ℝ, SurfWeights d d Wb w →
      ∀ ρ : EvKey (SVert d d) → ℕ, IsTieRule ρ →
      ∀ μ : PMF (Set (surfGraph d d).edgeSet), (surfW d d w).HasEdgeRate μ (ξ * p) →
        (surfW d d w).avg μ (fun N => (surfW d d w).parRuntime P Q ρ
          (dVasym (291 * (surfW d d w).wmax) 320) (bVasym (72 * (surfW d d w).wmax) 320)
          ((surfW d d w).syndrome N)) / (d : ℝ≥0∞) ≤
        ENNReal.ofReal δ) := by sorry

end ParSparseBlossom

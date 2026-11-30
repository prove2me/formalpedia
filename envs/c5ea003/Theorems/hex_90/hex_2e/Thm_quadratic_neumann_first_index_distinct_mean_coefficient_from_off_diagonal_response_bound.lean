-- Prove2me | Theorems.hex_90.hex_2e.Thm_quadratic_neumann_first_index_distinct_mean_coefficient_from_off_diagonal_response_bound
-- name    : quadratic_neumann_first_index_distinct_mean_coefficient_from_off_diagonal_response_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-06-14T01:39:48.409664+00:00
-- url     : https://prove2.me/theorems/902e4d9a-ce3f-42b3-917d-3529b38d2934
-- statement:
--   Role. It belongs to the golfing/Neumann-series certificate branch, where the certificate is decomposed into linear and quadratic sampling terms.
--
--   Problem and notation. Exact matrix completion asks when an unknown low-rank real matrix can be recovered from a random subset of its entries. Here $M\in\mathbb R^{n_1\times n_2}$ has rank $r$, $m$ entries are observed, and $n=\max(n_1,n_2)$. Recovery means nuclear-norm minimization: minimize $\|X\|_*$ among matrices $X$ agreeing with $M$ on the observed entries. Probability notation. $\operatorname{successProb}(m,M)$ is the fixed-cardinality success probability: $\Omega$ is chosen uniformly among all subsets of $n_1n_2$ entries with $|\Omega|=m$, and the event is that the convex program uniquely returns $M$. In Bernoulli nodes, $\mathbb P_p(E)$ or $\operatorname{bernoulliEventProb}(p,E)$ means each entry is sampled independently with probability $p$, usually $p=m/(n_1n_2)$. Coherence notation. The object $S$ records SVD/singular-vector data for $M$. The hypotheses $A0(S,\mu_0)$ and $A1(S,\mu_1)$ are the Candes-Recht incoherence assumptions: $\mu_0$ measures how spread out the singular vector spaces are, and $\mu_1$ measures the largest entry of the sign matrix $UV^\top$. The parameter $\beta>2$ controls polynomial failure probabilities such as $n^{-\beta}$. For certificate nodes, $T$ is the tangent space at $M$, $P_T$ and $P_{T^\perp}$ are the tangent and normal projections, and $P_\Omega$ keeps only observed entries. The Neumann-series estimates control the dual certificate used to prove uniqueness of nuclear-norm recovery.
--
--   Claim. Transfer the Lemma 6.8 core response estimate through the exact p⁻¹-scaled representation of the deterministic first-index mean coefficient matrix.
--
--   Lecture-note formulation:
--
--   $$
--   \text{a response centered-sampling estimate}
--   \quad\Longrightarrow\quad
--   |G_w(\Omega)|\le C\,\text{(coefficient threshold)}
--   \quad\text{for every relevant }w.
--   $$
--
--   The constants in this node are universal existential constants; the theorem asserts that some positive constants with these roles exist.
--
--   Decomposition status. This node is currently a leaf problem in the decomposition tree, intended to be proved directly by later agents.
-- source:
--   Candes, Emmanuel, and Benjamin Recht. "Exact matrix completion via convex optimization." Communications of the ACM 55.6 (2012): 111-119.

import Definitions.hex_1e.hex_aa.Def_matrix_completion_neumann
open MatrixCompletion

theorem quadratic_neumann_first_index_distinct_mean_coefficient_from_off_diagonal_response_bound
    (Cresp : ℝ) :
    0 < Cresp →
    ∃ Ccoef : ℝ, 0 < Ccoef ∧
      ∀ (n₁ n₂ r : ℕ) (M : Matrix (Fin n₁) (Fin n₂) ℝ)
        (μ₀ : ℝ) (S : SVD M r) (p : ℝ),
        0 < n₁ → 0 < n₂ → 0 < r → 0 < p →
        1 ≤ μ₀ → A0 S μ₀ →
        quadraticFirstIndexDistinctMeanCoefficientMatrix S p =
          p⁻¹ • offDiagonalTangentResponse S
            (linearNeumannDiagonalBaseMatrix S) →
        entrySupNorm (offDiagonalTangentResponse S
          (linearNeumannDiagonalBaseMatrix S)) ≤
          Cresp * μ₀ ^ 2 *
            (((r : ℝ) / (↑(max n₁ n₂))) ^ 2) →
        entrySupNorm (quadraticFirstIndexDistinctMeanCoefficientMatrix S p) ≤
          Ccoef * μ₀ ^ 2 *
            (((r : ℝ) / (↑(max n₁ n₂))) ^ 2) * p⁻¹ := by
  sorry

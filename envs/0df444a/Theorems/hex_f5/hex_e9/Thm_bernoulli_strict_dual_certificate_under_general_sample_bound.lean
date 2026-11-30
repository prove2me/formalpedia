-- Prove2me | Theorems.hex_f5.hex_e9.Thm_bernoulli_strict_dual_certificate_under_general_sample_bound
-- name    : bernoulli_strict_dual_certificate_under_general_sample_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-06-13T23:13:22.241834+00:00
-- url     : https://prove2.me/theorems/f5e9d0bb-03e8-493f-80cf-a78177e60824
-- statement:
--   Role. It belongs to the dual-certificate branch, controlling the certificate that proves uniqueness of nuclear-norm recovery.
--
--   Problem and notation. Exact matrix completion asks when an unknown low-rank real matrix can be recovered from a random subset of its entries. Here $M\in\mathbb R^{n_1\times n_2}$ has rank $r$, $m$ entries are observed, and $n=\max(n_1,n_2)$. Recovery means nuclear-norm minimization: minimize $\|X\|_*$ among matrices $X$ agreeing with $M$ on the observed entries. Probability notation. $\operatorname{successProb}(m,M)$ is the fixed-cardinality success probability: $\Omega$ is chosen uniformly among all subsets of $n_1n_2$ entries with $|\Omega|=m$, and the event is that the convex program uniquely returns $M$. In Bernoulli nodes, $\mathbb P_p(E)$ or $\operatorname{bernoulliEventProb}(p,E)$ means each entry is sampled independently with probability $p$, usually $p=m/(n_1n_2)$. Coherence notation. The object $S$ records SVD/singular-vector data for $M$. The hypotheses $A0(S,\mu_0)$ and $A1(S,\mu_1)$ are the Candes-Recht incoherence assumptions: $\mu_0$ measures how spread out the singular vector spaces are, and $\mu_1$ measures the largest entry of the sign matrix $UV^\top$. The parameter $\beta>2$ controls polynomial failure probabilities such as $n^{-\beta}$. For certificate nodes, $T$ is the tangent space at $M$, $P_T$ and $P_{T^\perp}$ are the tangent and normal projections, and $P_\Omega$ keeps only observed entries. The Neumann-series estimates control the dual certificate used to prove uniqueness of nuclear-norm recovery.
--
--   Claim. Under the general Candes-Recht sample lower bound, the least-squares dual certificate construction yields a strict dual certificate with high probability in the Bernoulli model. This is the Section 4.3 Neumann-series/certificate part, stated at the theorem-regime level before splitting into Lemmas 4.4-4.8.
--
--   Lecture-note formulation:
--
--   $$
--   \langle Y,H\rangle
--   \le \langle UV^\top,P_T H\rangle+\left\|P_{T^\perp}H\right\|_\*
--   \quad\text{with strict inequality for every nonzero feasible }H.
--   $$
--
--   The constants in this node are universal existential constants; the theorem asserts that some positive constants with these roles exist.
--
--   Decomposition status. A corresponding proof sketch reduces this node to smaller mathematical subclaims. The checked reduction uses 4 subclaims: Bernoulli least squares certificate exists under general sample bound; Bernoulli least squares certificate normal bound under general sample bound; Bernoulli strict dual certificate from least squares certificate bounds; sample ratio between zero and one.
-- source:
--   Candes, Emmanuel, and Benjamin Recht. "Exact matrix completion via convex optimization." Communications of the ACM 55.6 (2012): 111-119.

import Definitions.hex_8d.hex_07.Def_matrix_completion_tangent
open MatrixCompletion

theorem bernoulli_strict_dual_certificate_under_general_sample_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ C' : ℝ, C ≤ C' →
      ∀ (β : ℝ), 2 < β →
      ∀ (n₁ n₂ r m : ℕ) (M : Matrix (Fin n₁) (Fin n₂) ℝ)
        (μ₀ μ₁ : ℝ) (S : SVD M r),
        0 < n₁ → 0 < n₂ → 0 < r → m ≤ n₁ * n₂ →
        1 ≤ μ₀ → 1 ≤ μ₁ →
        A0 S μ₀ → A1 S μ₁ →
        (m : ℝ) ≥
          C' * max (max (μ₁ ^ 2) (Real.sqrt μ₀ * μ₁))
                  (μ₀ * Real.rpow (↑(max n₁ n₂)) ((1 : ℝ) / 4))
            * (↑(max n₁ n₂)) * (r : ℝ) * (β * Real.log (↑(max n₁ n₂))) →
        bernoulliEventProb ((m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)))
            (fun Omega => ∃ Y : Matrix (Fin n₁) (Fin n₂) ℝ,
              StrictDualCertificate Omega S Y) ≥
          1 - c * Real.rpow (↑(max n₁ n₂)) (-β) := by
  sorry

-- Prove2me | Theorems.hex_e2.hex_54.Thm_DistMonogamy_lemma_13
-- name    : DistMonogamy.lemma_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:08.415399+00:00
-- url     : https://prove2.me/theorems/e254f48c-f3f7-5f94-bdea-18acb7f3641b
-- title:
--   Lemma 13 (variational form of $\vartheta_\mu(G)$): $\vartheta_\mu(G)=\max\{\lambda_{\max}(V): V\succeq0,\ V_{ii}=1,\ |V_{ij}|\le\mu\ \forall\{i,j\}\in E\}$
-- statement:
--   For any finite graph $G$ on $N$ vertices and any $\mu\ge0$,
--   $$\vartheta_\mu(G)=\max\big\{\lambda_{\max}(V):V\in\mathbb C^{N\times N},\ V\succeq0,\ V_{ii}=1,\ |V_{ij}|\le\mu\ \forall\{i,j\}\in E\big\}:$$
--   $\vartheta_\mu(G)$ is the value $\lambda_{\max}(V)$ of some feasible $V$, and $\lambda_{\max}(V)\le\vartheta_\mu(G)$ for every feasible $V$.
--
--   Differences from the source:
--   - encoding: G on N vertices, V ∈ ℂ^{N×N} → vertex set any finite type V, matrices indexed by V; reason: N = |V|; a relabeling of the vertices
--   - encoding: ϑ_µ(G) = max{…} (S1.1), with ϑ_µ the max of Eq. (2) → IsGreatest {λ_max V | V feasible} (theta G µ), theta = sSup of the Eq. (2) values; reason: IsGreatest is 'is the maximum'; theta is the supremum of a nonempty bounded set, so the equality of the two maxima (including the attainment in Eq. (2)) is what the item asserts
-- source:
--   Ahmed and Smith, arXiv:2607.08591v2, Lemma 13, p. 7

import Mathlib
import Definitions.hex_cd.hex_8c.Def_DistMonogamy_Theta

set_option autoImplicit false

open Matrix ComplexOrder

namespace DistMonogamy

/-- Lemma 13 (Variational form of `ϑ_µ(G)`), arXiv:2607.08591v2, p. 7, Eq. (S1.1).
For any finite graph `G` on `N = |V|` vertices and any `µ ≥ 0`, `ϑ_µ(G)` is the maximum of
`λ_max(V)` over positive semidefinite complex `N × N` matrices `V` with unit diagonal and
`|V_ij| ≤ µ` on every edge `{i,j}`: `ϑ_µ(G)` belongs to this set of values and bounds it. -/
theorem lemma_13 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (μ : ℝ)
    (hμ : 0 ≤ μ) :
    IsGreatest
      {t : ℝ | ∃ M : Matrix V V ℂ, M.PosSemidef ∧ (∀ i, M i i = 1) ∧
        (∀ i j, G.Adj i j → ‖M i j‖ ≤ μ) ∧ t = lambdaMax M}
      (theta G μ) := by sorry

end DistMonogamy

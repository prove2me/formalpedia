-- Prove2me | Theorems.hex_f0.hex_4a.Thm_WhitneyEmbedding_residual_linear_comp_immersion
-- name    : WhitneyEmbedding.residual_linear_comp_immersion
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T21:38:18.535537+00:00
-- url     : https://prove2.me/theorems/f04a51af-a277-5d39-b504-bf5ea98a29c6
-- title:
--   Generic linear maps $L:\mathbb R^N\to\mathbb R^k$, $k\ge 2n$, keep an immersion an immersion
-- statement:
--   Let $M$ be a Hausdorff, second-countable smooth real $n$-manifold without boundary, and let $G:M\to\mathbb R^N$ be a smooth immersion, i.e. $dG_x$ is injective for every $x\in M$. Let $k\ge 2n$.
--
--   Then for a **residual** (comeagre) set of linear maps $L\in\operatorname{Hom}(\mathbb R^N,\mathbb R^k)$, the composite $L\circ G:M\to\mathbb R^k$ is again an immersion:
--   $$d(L\circ G)_x=L\circ dG_x\ \text{ is injective for every } x\in M .$$
--
--   This is the immersion half of the general-position step behind the Whitney immersion and embedding theorems. The linear maps that kill some nonzero tangent vector $dG_x(u)$ are parametrized by a manifold of dimension $(2n-1)+\dim\operatorname{Hom}-k<\dim\operatorname{Hom}$. Their set is therefore a countable union of closed nowhere dense sets, so its complement is residual.
--
--   **Formalization note.** Genericity is expressed with Mathlib's filter `residual`, i.e. the set of good $L$ contains a countable intersection of open dense subsets of the finite-dimensional normed space of continuous linear maps. The space is a Baire space, so finitely many such conditions can be imposed simultaneously.
-- source:
--   Classical general-position step in the proof of the Whitney immersion theorem: H. Whitney, Differentiable manifolds, Ann. of Math. 37 (1936), pp. 645-680; H. Whitney, The singularities of a smooth n-manifold in (2n-1)-space, Ann. of Math. 45 (1944), pp. 247-293. See also J. M. Lee, Introduction to Smooth Manifolds, 2nd ed., GTM 218, Ch. 6 (Whitney immersion via generic projections) and M. W. Hirsch, Differential Topology, GTM 33, Ch. 3 (genericity stated as residual sets).

import Mathlib
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem WhitneyEmbedding.residual_linear_comp_immersion (n : ℕ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
    (N : ℕ) (G : M → EuclideanSpace ℝ (Fin N))
    (hG : ContMDiff (𝓡 n) (𝓡 N) ∞ G)
    (hGd : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 N) G x))
    (k : ℕ) (hk : 2 * n ≤ k) :
    ∀ᶠ (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k))
      in residual (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)),
      ∀ x, Injective (mfderiv (𝓡 n) (𝓡 k) (L ∘ G) x) := by sorry

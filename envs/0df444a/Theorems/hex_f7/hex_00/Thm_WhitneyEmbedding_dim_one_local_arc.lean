-- Prove2me | Theorems.hex_f7.hex_00.Thm_WhitneyEmbedding_dim_one_local_arc
-- name    : WhitneyEmbedding.dim_one_local_arc
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T09:32:23.559931+00:00
-- url     : https://prove2.me/theorems/f70026b2-3253-5f4d-83ce-47a778c8650a
-- title:
--   Every point of a smooth $1$-manifold has arbitrarily small arc neighbourhoods
-- statement:
--   Let $M$ be a Hausdorff, second-countable smooth $1$-manifold without boundary. Call an open set $U\subseteq M$ an **arc** if there is a smooth function $\psi:M\to\mathbb R$ with $\psi(U)=(-1,1)$ such that $\psi|_U$ is a topological embedding with $d\psi_y\ne0$ for all $y\in U$ (that is, $U$ is smoothly diffeomorphic to an open interval).
--
--   Let $W\subseteq M$ be open and $y\in W$. Then there is an open arc $U$ with $y\in U\subseteq W$.
--
--   This is the local input to the classification of $1$-manifolds: small coordinate intervals are arcs.
--
--   **Formalization note.** Arcs and circles are described by maps defined on all of $M$, so no open-submanifold structure is needed.
-- source:
--   D. Gale, The classification of 1-manifolds: a take-home exam, Amer. Math. Monthly 94 (1987), pp. 170-175; J. Milnor, Topology from the Differentiable Viewpoint, Appendix: Classifying 1-manifolds.

import Mathlib
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem WhitneyEmbedding.dim_one_local_arc
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] [T2Space M] [SecondCountableTopology M]
    (W : Set M) (hW : IsOpen W) (y : M) (hy : y ∈ W) :
    ∃ U ⊆ W, y ∈ U ∧ IsOpen U ∧
    (∃ ψ : M → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ψ ∧ ψ '' U = Ioo (-1) 1 ∧
      IsEmbedding ((U).restrict ψ) ∧ ∀ y ∈ U, Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) ψ y)) := by sorry

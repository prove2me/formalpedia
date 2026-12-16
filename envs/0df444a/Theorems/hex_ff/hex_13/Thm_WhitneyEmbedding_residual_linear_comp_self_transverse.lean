-- Prove2me | Theorems.hex_ff.hex_13.Thm_WhitneyEmbedding_residual_linear_comp_self_transverse
-- name    : WhitneyEmbedding.residual_linear_comp_self_transverse
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T21:37:52.259561+00:00
-- url     : https://prove2.me/theorems/ff13b7ec-9629-5711-866e-a1ecc88cc339
-- title:
--   Generic linear maps make the double points of $L\circ G$ transverse
-- statement:
--   Let $M$ be a Hausdorff, second-countable smooth real $n$-manifold without boundary, let $G:M\to\mathbb R^N$ be a smooth **injective** map, and let $k\ge 0$.
--
--   Then for a **residual** (comeagre) set of linear maps $L\in\operatorname{Hom}(\mathbb R^N,\mathbb R^k)$, the map $f=L\circ G$ is self-transverse: whenever $x\ne y$ and $f(x)=f(y)$,
--   $$\operatorname{im}(df_x)+\operatorname{im}(df_y)=\mathbb R^k .$$
--
--   Equivalently, $0$ is a regular value of $(x,y)\mapsto L(G(x)-G(y))$ on $M\times M\setminus\Delta$. When $k>2n$ this means that $L\circ G$ is generically injective. When $k=2n$ its double points are isolated and transverse. This is the double-point half of the general-position step of Whitney's strong embedding theorem. Classically it follows from the parametric transversality theorem: the family $\Phi(x,y,L)=L(G(x)-G(y))$ is a submersion in the $L$-variable because $G(x)\ne G(y)$, and Sard's theorem applies.
--
--   **Formalization note.** Transversality is stated as: the linear span of the union of the ranges of the two differentials is the whole space. Genericity is expressed with Mathlib's filter `residual` on the space of continuous linear maps. No immersion hypothesis on $G$ is needed.
-- source:
--   Parametric transversality theorem applied to the family Phi(x,y,L)=L(G(x)-G(y)) on (M x M minus the diagonal) x Hom(R^N,R^k): V. Guillemin and A. Pollack, Differential Topology, Prentice-Hall 1974, Ch. 2 §3 (Transversality Theorem); J. M. Lee, Introduction to Smooth Manifolds, 2nd ed., GTM 218, Ch. 6 (Parametric Transversality Theorem); M. W. Hirsch, Differential Topology, GTM 33, Ch. 3. This is the double-point half of the general-position step in H. Whitney, The self-intersections of a smooth n-manifold in 2n-space, Ann. of Math. 45 (1944), pp. 220-246.

import Mathlib
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem WhitneyEmbedding.residual_linear_comp_self_transverse (n : ℕ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
    (N : ℕ) (G : M → EuclideanSpace ℝ (Fin N))
    (hG : ContMDiff (𝓡 n) (𝓡 N) ∞ G) (hGi : Injective G) (k : ℕ) :
    ∀ᶠ (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k))
      in residual (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)),
      ∀ x y, x ≠ y → (L ∘ G) x = (L ∘ G) y →
        Submodule.span ℝ
          ((Set.range (mfderiv (𝓡 n) (𝓡 k) (L ∘ G) x) ∪
            Set.range (mfderiv (𝓡 n) (𝓡 k) (L ∘ G) y) :
              Set (EuclideanSpace ℝ (Fin k)))) = ⊤ := by sorry

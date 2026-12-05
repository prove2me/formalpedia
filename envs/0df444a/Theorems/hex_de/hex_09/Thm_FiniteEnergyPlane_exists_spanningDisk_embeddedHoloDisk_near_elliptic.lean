-- Prove2me | Theorems.hex_de.hex_09.Thm_FiniteEnergyPlane_exists_spanningDisk_embeddedHoloDisk_near_elliptic
-- name    : FiniteEnergyPlane.exists_spanningDisk_embeddedHoloDisk_near_elliptic
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T19:47:47.628098+00:00
-- url     : https://prove2.me/theorems/de0912a3-6b65-5578-bb02-0b6c192ee855
-- title:
--   An embedded pseudoholomorphic disk near a nicely elliptic point, for one compatible $J$
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with Reeb field $R$ and contact planes $\xi$, and let $\tilde J$ denote the symplectization structure on $\mathbb{R}^4\setminus\{0\}\cong\mathbb{R}\times S$ determined by a compatible $J$ on $\xi$. Let $P=(x,T)$ be a periodic Reeb orbit and $e$ a special spanning disk for $P$ with singular point $e(z_0)$. Suppose the positive area of $e$ satisfies $\int_{\mathring D}\max(\omega_0(\partial_se,\partial_te),0)<C$, and let $U$ be a neighbourhood of $z_0$. Then there are
--
--   1. a special spanning disk $e'$ for $P$ with singular point $e'(z_0)=e(z_0)$, equal to $e$ off $U$, of positive area less than $C$;
--   2. a compatible $J_0$ and an embedded $\tilde J_0$-holomorphic disk $u_0:\bar D\to\mathbb{R}\times S$ with boundary loop in $\{0\}\times e'(\mathring D)$, of winding number $1$ around $e'(z_0)$, whose projection to $S$ is disjoint from $x(\mathbb{R})$.
--
--   Here $\mathring D$ is the open unit disk and $\bar D$ the closed one. The statement provides one embedded disk near the singular point, for one compatible structure, with control on the spanning disk away from that point.
--
--   **Formalization Note** The terms special spanning disk and embedded holomorphic disk are `IsSpecialSpanningDisk` and `IsEmbeddedHoloDisk` of `FiniteEnergyPlane_SpanningDisk`; the boundary set is `ball 0 1`, the projection to $S$ is `proj H`, and the positive area is `diskArea`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorem 36; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, Lemma 3.5

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), Theorem 36; Hryniewicz (2014), § 3.2, for one complex structure. Let `e` be a
special spanning disk for `P` with singular point `e z₀` and positive area less than `C`, and let `U` be a
neighbourhood of `z₀`. There are a special spanning disk `e'` with the same singular point, equal to `e` off `U`
and of positive area less than `C`, a compatible `J₀`, and an embedded `J̃₀`-holomorphic disk with boundary on
`e'`, winding once around the singular point, whose projection to `S` is disjoint from `x(ℝ)`. -/
theorem exists_spanningDisk_embeddedHoloDisk_near_elliptic (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (C : ℝ) (hC : diskArea e < ENNReal.ofReal C) (U : Set ℂ) (hU : U ∈ 𝓝 z₀) :
    ∃ e' : ℂ → V 1, IsSpecialSpanningDisk H P e' z₀ ∧ e' z₀ = e z₀ ∧ (∀ z ∉ U, e' z = e z) ∧
      diskArea e' < ENNReal.ofReal C ∧
      ∃ J₀ : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J₀ ∧
        ∃ u₀ : ℂ → V 1, IsEmbeddedHoloDisk H J₀ e' z₀ (ball 0 1) u₀ ∧
          ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u₀ z) ∉ Set.range P.x := by
  sorry

end FiniteEnergyPlane

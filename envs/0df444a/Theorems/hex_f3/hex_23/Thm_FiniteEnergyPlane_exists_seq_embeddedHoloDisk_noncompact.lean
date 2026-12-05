-- Prove2me | Theorems.hex_f3.hex_23.Thm_FiniteEnergyPlane_exists_seq_embeddedHoloDisk_noncompact
-- name    : FiniteEnergyPlane.exists_seq_embeddedHoloDisk_noncompact
-- status  : Open
-- author  : @Mazecto
-- created : 2026-12-05T10:12:58.864729+00:00
-- url     : https://prove2.me/theorems/f323ad44-7b5d-52a2-b2e2-435a3ba68530
-- title:
--   A non-compact sequence of embedded holomorphic disks with boundary on a special spanning disk
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with Reeb field $R$ and contact planes $\xi$, and $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, with induced almost complex structure $\tilde J$ on $\mathbb{R}\times S$. Let $P=(x,T)$ be a prime periodic Reeb orbit and $e$ a special spanning disk for $P$ with singular point $e(z_0)$. Let $u_0$ be an embedded $\tilde J$-holomorphic disk with boundary loop in $e(\mathring D)$ of winding number $1$ around $e(z_0)$, disjoint from $\mathbb{R}\times x(\mathbb{R})$. Fix three distinct points $q_1,q_2,q_3$ of $\partial D$.
--
--   Then there are a compact set $K\subset D$ with $z_0\notin K$ and a sequence $(u_n)$ of embedded $\tilde J$-holomorphic disks with the following properties:
--   - the boundary loop of each $u_n$ lies in $e(\mathring D\cap K)$ and has winding number $1$ around $e(z_0)$;
--   - each $u_n$ is disjoint from $\mathbb{R}\times x(\mathbb{R})$;
--   - $u_n(1)$, $u_n(i)$ and $u_n(-1)$ lie on the characteristic leaves of $e$ through $q_1$, $q_2$ and $q_3$ respectively;
--   - no subsequence of $(u_n)$ converges in $C^\infty(D)$ to an embedded $\tilde J$-holomorphic disk whose boundary loop lies in $e(D)$ and has winding number $1$ around $e(z_0)$.
--
--   $D$ is the closed unit disk and $\mathring D$ the open one.
--
--   Role: this is the non-compactness of the family of embedded disks through $u_0$; it feeds the analysis of the limit at the end of the family.
--
--   **Formalization Note** The disks are `IsEmbeddedHoloDisk` of `FiniteEnergyPlane_SpanningDisk`, with the boundary set `ball 0 1` for $u_n$ and `closedBall 0 1` for the excluded limits; the boundary loop of $u_n$ is $t\mapsto e(c_n(t))$ with `HasDiskBoundary e z₀ K`. "On the leaf through $q$" is `SameLeaf e (c n t) q` at $t=0,\tfrac14,\tfrac12$. Convergence in $C^\infty(D)$ is `TendstoCInftyLocWithin … (closedBall 0 1) ∅`, derivatives taken within the closed disk.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, A characterization of the tight 3-sphere II, Comm. Pure Appl. Math. 52 (1999), 1139–1177, Proposition 3.2 (i), (iii), (v); U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), § 3.2

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999, tight 3-sphere II), Proposition 3.2 (i), (iii), (v); Hryniewicz (2014), § 3.2.
Let `e` be a special spanning disk for the prime orbit `P`, and let `u₀` be an embedded `J̃`-holomorphic disk with
boundary loop in `e` of the open unit disk, winding once around `e z₀` and disjoint from `ℝ × x(ℝ)`. Fix three
distinct points `q₁, q₂, q₃` of the unit circle. Then there are a compact set `K` in the closed unit disk with
`z₀ ∉ K` and a sequence of embedded `J̃`-holomorphic disks `u n`, with boundary loops in `e` of the open disk and
in `e(K)`, winding once around `e z₀`, disjoint from `ℝ × x(ℝ)`, whose boundary points at `1, i, -1` lie on the
characteristic leaves through `q₁, q₂, q₃`, such that no subsequence converges in `C^∞` on the closed disk to an
embedded `J̃`-holomorphic disk with boundary loop in `e` of the closed disk winding once around `e z₀`. -/
theorem exists_seq_embeddedHoloDisk_noncompact (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (u₀ : ℂ → V 1) (hu₀ : IsEmbeddedHoloDisk H J e z₀ (ball 0 1) u₀)
    (hdis : ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u₀ z) ∉ Set.range P.x)
    (q₁ q₂ q₃ : ℂ) (hq₁ : q₁ ∈ sphere (0 : ℂ) 1) (hq₂ : q₂ ∈ sphere (0 : ℂ) 1)
    (hq₃ : q₃ ∈ sphere (0 : ℂ) 1) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ : q₁ ≠ q₃) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ closedBall 0 1 ∧ z₀ ∉ K ∧
      ∃ (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ),
        (∀ n, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) (u n)) ∧
        (∀ n, HasDiskBoundary e z₀ K (u n) (c n)) ∧
        (∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u n z) ∉ Set.range P.x) ∧
        (∀ n, SameLeaf e (c n 0) q₁ ∧ SameLeaf e (c n (1 / 4)) q₂ ∧ SameLeaf e (c n (1 / 2)) q₃) ∧
        ∀ φ : ℕ → ℕ, StrictMono φ → ∀ v : ℂ → V 1,
          IsEmbeddedHoloDisk H J e z₀ (closedBall 0 1) v →
          ¬ TendstoCInftyLocWithin (fun n => u (φ n)) v (closedBall 0 1) ∅ := by
  sorry

end FiniteEnergyPlane

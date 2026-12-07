-- Prove2me | Theorems.hex_fe.hex_31.Thm_FiniteEnergyPlane_exists_holoDisk_C1_close_of_isXiClose
-- name    : FiniteEnergyPlane.exists_holoDisk_C1_close_of_isXiClose
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T20:51:51.872531+00:00
-- url     : https://prove2.me/theorems/fe31db9c-c8b9-5b08-b5d0-8a1c9d0e3c23
-- title:
--   Pseudoholomorphic disks $C^1$-close to a given embedded disk with boundary on a disk in $S$, for every $J$ that is $C^k$-close
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, and let $\tilde J$ denote the symplectization structure on $\mathbb{R}^4\setminus\{0\}\cong\mathbb{R}\times S$ determined by a compatible $J$ on $\xi$. Let $e$ be a smooth map embedding the open disk of radius $\rho>1$ into $S$, whose characteristic field vanishes on that disk exactly at one point $z_0$ of the open unit disk $\mathring D$, which is positive and nicely elliptic. Let $J_0$ be compatible and let $u_0$ be an embedded $\tilde J_0$-holomorphic disk on the closed unit disk $\bar D$ whose boundary loop is $u_0(e^{2\pi i t})=e(c_0(t))$, where $c_0$ is a loop in $\mathring D$ of winding number $1$ around $z_0$.
--
--   Then for every $\delta>0$ there are an integer $k\ge 0$ and $\varepsilon>0$ such that for every compatible $J$ with
--   $$\|D^m(J-J_0)(x)\|\le\varepsilon\qquad(0\le m\le k,\ x\in S)$$
--   there are a map $u$, smooth on $\bar D$ and $\tilde J$-holomorphic on $\mathring D$, and a continuous loop $c$ in $\mathring D$ with
--   $$u(e^{2\pi i t})=e(c(t)),\qquad |c(t)-c_0(t)|\le\delta\quad(t\in\mathbb{R}),$$
--   $$|u(z)-u_0(z)|\le\delta,\qquad \|Du(z)-Du_0(z)\|\le\delta\quad(z\in\bar D).$$
--
--   So every compatible structure sufficiently $C^k$-close to $J_0$ admits a pseudoholomorphic disk with boundary on $e(\mathring D)$ that is $C^1$-close to $u_0$, with boundary parametrization close to that of $u_0$. This is the existence statement behind the persistence of such disks under perturbations of $J$.
--
--   **Formalization Note** The hypotheses on $e$ are `IsEmbeddedDisk H e ρ` and `HasNicelyEllipticPoint e z₀ ρ`; $u_0$ satisfies `IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀`, and its boundary loop $c_0$ is given explicitly through `HasDiskBoundary e z₀ (ball 0 1) u₀ c₀`. Closeness of $J$ is `IsXiClose H k ε J J₀`. Derivatives on $\bar D$ are `fderivWithin ℝ · (closedBall 0 1)`, and the boundary point $e^{2\pi i t}$ is `ccwLoop 1 t`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, Lemma 3.5

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3; Hryniewicz (2014), Lemma 3.5. Let `e` embed the disk of radius `ρ > 1` into `S` with
exactly one characteristic zero `z₀` there, positive and nicely elliptic, and let `u₀` be an embedded
`J̃₀`-holomorphic disk whose boundary loop is `t ↦ e (c₀ t)` with `c₀` in the open unit disk, winding once
around `z₀`. For every `δ > 0` there are `k` and `ε > 0` such that for every compatible `J` that is `ε`-close
to `J₀` in `C^k` there is a map `u`, smooth on the closed unit disk and `J̃`-holomorphic on the open disk,
whose boundary loop is `t ↦ e (c t)` for a continuous loop `c` in the open unit disk, with `c` uniformly
`δ`-close to `c₀`, and with `u` and its derivative (within the closed disk) uniformly `δ`-close to `u₀`
and its derivative on the closed disk. -/
theorem exists_holoDisk_C1_close_of_isXiClose (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J → IsXiClose H k ε J J₀ →
        ∃ (u : ℂ → V 1) (c : ℝ → ℂ), ContDiffOn ℝ ∞ u (closedBall 0 1) ∧
          JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u ∧ Continuous c ∧
          (∀ t, c t ∈ ball (0 : ℂ) 1 ∧ u (ccwLoop 1 t) = e (c t) ∧ ‖c t - c₀ t‖ ≤ δ) ∧
          ∀ z ∈ closedBall (0 : ℂ) 1, ‖u z - u₀ z‖ ≤ δ ∧
            ‖fderivWithin ℝ u (closedBall 0 1) z - fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤ δ := by
  sorry

end FiniteEnergyPlane

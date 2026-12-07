-- Prove2me | Theorems.hex_f4.hex_3d.Thm_FiniteEnergyPlane_sobolevNorm_one_linearization_sub_le_of_dbarJ_chart_eq_zero
-- name    : FiniteEnergyPlane.sobolevNorm_one_linearization_sub_le_of_dbarJ_chart_eq_zero
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-07T18:03:34.665064+00:00
-- url     : https://prove2.me/theorems/f43dd080-df5b-51ec-a553-934a647383ad
-- title:
--   The linearized operator on the difference of two small holomorphic sections in a chart is quadratically small
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$ and $J_0$ a smooth $d\lambda_0$-compatible complex structure on $\xi$; let $e$, $z_0$, $u_0$, $c_0$ be as in `FiniteEnergyPlane.exists_dbarJ_chart_residual_estimates` ($u_0$ an embedded $\tilde J_0$-holomorphic disk with boundary on $e$). Let $\Phi:\mathbb{C}\times\mathbb{R}^4\to\mathbb{R}^4$ be smooth on $\bar D\times B_r$ with $\Phi(z,0)=u_0(z)$ and $D_v\Phi(z,0)=\mathrm{id}$, where $D$ is the open and $\bar D$ the closed unit disk, and let $2<p<\infty$. Write
--   $$L\eta=\frac{d}{d\tau}\Big|_{\tau=0}\bar\partial_{\tilde J_0}(u_0+\tau\eta),\qquad \bar\partial_{\tilde J_0}w=\partial_s w+\tilde J_0(w)\,\partial_t w .$$
--
--   Then there are $\rho_1>0$ and $K\ge0$ such that: if $\xi,\xi'$ are smooth on $\bar D$, both $z\mapsto\Phi(z,\xi(z))$ and $z\mapsto\Phi(z,\xi'(z))$ are $\tilde J_0$-holomorphic on $D$, and for some $s\le\rho_1$ we have $|\xi|,|\xi'|\le s$ on $\bar D$ and $\|D\xi\|,\|D\xi'\|\le s$ on $D$, then
--   $$\|L(\xi'-\xi)\|_{W^{1,p}(D)}\le K\big(s+\|\xi\|_{W^{2,p}(D)}\big)\,\|\xi'-\xi\|_{W^{2,p}(D)} .$$
--
--   Role: two holomorphic sections of the chart that are $C^1$-small differ, to first order, by an almost-kernel element of the linearized operator; with $\xi=0$ it bounds $L\xi'$ for a single holomorphic section. Used for local uniqueness of embedded holomorphic disks (Hofer 1993, Theorem 18).
--
--   **Formalization Note** The hypotheses on $\Phi$ are those of `FiniteEnergyPlane.exists_dbarJ_chart_residual_estimates`. $W^{k,p}(D)$ norms are `DbarRegularity.sobolevNorm k p (ball 0 1)`, in `ℝ≥0∞`; $L(\xi'-\xi)$ is the map `fun z => deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • (ξ' - ξ)) z) 0`; holomorphy is `JHolomorphic.dbarJ (Jtilde H J₀) (fun w => Φ (w, ξ w)) z = 0` on `ball 0 1`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3. Setting as in `FiniteEnergyPlane.exists_dbarJ_chart_residual_estimates`: `Φ` is
smooth on `closedBall 0 1 ×ˢ ball 0 r` with `Φ (z, 0) = u₀ z` and derivative in `v` at `0` the identity,
and `2 < p < ∞`. Write `L η = d/dτ|₀ ∂̄_{J̃₀}(u₀ + τ η)`. There are `ρ₁ > 0` and `K` such that for `ξ, ξ'`
smooth on the closed unit disk with `w ↦ Φ (w, ξ w)` and `w ↦ Φ (w, ξ' w)` both `J̃₀`-holomorphic on the
open disk `D`, and with `‖ξ‖, ‖ξ'‖ ≤ s` on the closed disk and `‖Dξ‖, ‖Dξ'‖ ≤ s` on `D` for some
`s ≤ ρ₁`,
`‖L (ξ' - ξ)‖_{W^{1,p}(D)} ≤ K (s + ‖ξ‖_{W^{2,p}(D)}) ‖ξ' - ξ‖_{W^{2,p}(D)}`. -/
theorem sobolevNorm_one_linearization_sub_le_of_dbarJ_chart_eq_zero (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (r : ℝ) (hr : 0 < r) (Φ : ℂ × V 1 → V 1)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ (ρ₁ : ℝ) (K : ℝ≥0), 0 < ρ₁ ∧ ∀ ξ ξ' : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) →
      ContDiffOn ℝ ∞ ξ' (closedBall 0 1) → ∀ s : ℝ, s ≤ ρ₁ →
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖ξ z‖ ≤ s ∧ ‖ξ' z‖ ≤ s) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ ξ z‖ ≤ s ∧ ‖fderiv ℝ ξ' z‖ ≤ s) →
      (∀ z ∈ ball (0 : ℂ) 1, JHolomorphic.dbarJ (Jtilde H J₀) (fun w => Φ (w, ξ w)) z = 0) →
      (∀ z ∈ ball (0 : ℂ) 1, JHolomorphic.dbarJ (Jtilde H J₀) (fun w => Φ (w, ξ' w)) z = 0) →
      DbarRegularity.sobolevNorm 1 p (ball 0 1)
          (fun z => deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • (ξ' - ξ)) z) 0) ≤
        K * (ENNReal.ofReal s + DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ) *
          DbarRegularity.sobolevNorm 2 p (ball 0 1) (ξ' - ξ) := by
  sorry

end FiniteEnergyPlane

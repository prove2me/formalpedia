-- Prove2me | Theorems.hex_fb.hex_ef.Thm_RegChannelRenyi_lemma_3_14
-- name    : RegChannelRenyi.lemma_3_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:07.308136+00:00
-- url     : https://prove2.me/theorems/fbef5906-fca9-5c26-869e-2f633bf12afa
-- title:
--   Lemma 3.14: some spectral window projection v_x of v satisfies ⟨v_x,Hv_x⟩ ≤ ∫ω_L(t)⟨v,e^{itY}He^{−itY}v⟩dt; ω_L a probability density
-- statement:
--   For any Hermitian matrix $Y$, unit vector $v$, $0\le H\le1$ and $L>0$, let $P_x=1_{[x,x+L)}(Y)$. Then $t\mapsto\omega_L(t)\langle v,e^{itY}He^{-itY}v\rangle$ is integrable, and there exists $x$ with $P_xv\ne0$ such that $v_x=P_xv/\|P_xv\|$ satisfies $\langle v_x,Hv_x\rangle\le\int_{\mathbb R}\omega_L(t)\langle v,e^{itY}He^{-itY}v\rangle\,dt$ (115), where $\omega_L(t)=\frac{2\sin^2(Lt/2)}{\pi Lt^2}$ (116) is a probability density.
--
--   Differences from the source:
--   - encoding: ⟨v_x, H v_x⟩ and ⟨v, e^{itY} H e^{−itY} v⟩ → real parts; reason: both are real since H is Hermitian
--   - encoding: ω_L(t) at t = 0 → 0 (Lean division by zero); reason: a single point, irrelevant for the integral and the density property
--   - reading: the printed integral in (115) → integrability of the integrand stated as a conclusion clause; reason: the display presupposes the integral exists
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Lemma 3.14, p. 12

import Mathlib
import Definitions.hex_2c.hex_8d.Def_RegChannelRenyi_Variational

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology

noncomputable section

namespace RegChannelRenyi

/-- Lemma 3.14 (arXiv:2609.29885v1, p. 12): for Hermitian `Y`, a unit vector `v`,
`0 ≤ H ≤ 1` and `L > 0`, with `P_x = 1_{[x,x+L)}(Y)`, there is `x` with `P_x v ≠ 0` such that
`v_x = P_x v / ‖P_x v‖` satisfies `⟨v_x, H v_x⟩ ≤ ∫ ω_L(t) ⟨v, e^{itY} H e^{−itY} v⟩ dt` (115)
(the integrand being integrable), and `ω_L(t) = 2 sin²(Lt/2)/(πLt²)` (116) is a probability density. -/
theorem lemma_3_14 {d : Type} [Fintype d] [DecidableEq d] (Y : Matrix d d ℂ)
    (hY : Y.IsHermitian) (v : d → ℂ) (hv : IsUnitVec v) (H : Matrix d d ℂ)
    (hH0 : H.PosSemidef) (hH1 : (1 - H).PosSemidef) (L : ℝ) (hL : 0 < L) :
    let g : ℝ → ℝ := fun t => fejer L t * (star v ⬝ᵥ (expIt t Y * H * expIt (-t) Y) *ᵥ v).re
    MeasureTheory.Integrable g ∧
      (∃ x : ℝ, specProj (Set.Ico x (x + L)) Y *ᵥ v ≠ 0 ∧
        let w := specProj (Set.Ico x (x + L)) Y *ᵥ v
        let vx := ((Real.sqrt (star w ⬝ᵥ w).re)⁻¹ : ℂ) • w
        (star vx ⬝ᵥ H *ᵥ vx).re ≤ ∫ t, g t) ∧
      IsProbDensity (fejer L) := by sorry

end RegChannelRenyi

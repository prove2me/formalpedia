-- Prove2me | Theorems.hex_ec.hex_77.Thm_FiniteEnergyPlane_contDiffOn_one_halfDisk_of_eLpNorm_fderiv_fderiv_lt_top
-- name    : FiniteEnergyPlane.contDiffOn_one_halfDisk_of_eLpNorm_fderiv_fderiv_lt_top
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T15:11:06.819072+00:00
-- url     : https://prove2.me/theorems/ec776068-efb6-5f55-ab89-48371cbec43a
-- title:
--   A map with second derivatives in L^p (p > 2) on a half-disk is C¹ up to the boundary line
-- statement:
--   Let $p>2$, let $F$ be a finite-dimensional real normed space, and for $\rho\in\mathbb R$ put
--   $$D^+_\rho=\{|z|<\rho,\ \operatorname{Im}z\ge0\},\qquad D^+_{\rho,0}=\{|z|<\rho,\ \operatorname{Im}z>0\}.$$
--   Let $f:\mathbb C\to F$ be continuous on $D^+_\rho$ and of class $C^2$ on $D^+_{\rho,0}$, with
--   $$Df\in L^p(D^+_{\rho,0}),\qquad D^2f\in L^p(D^+_{\rho,0}).$$
--   Then for every $r<\rho$, $f$ is of class $C^1$ on $D^+_r$, up to the real axis.
--
--   Role: the half-disk counterpart of the embedding $W^{2,p}\subset C^1$, $p>2$, giving differentiability up to the boundary line; it complements the uniform sup bound `FiniteEnergyPlane.exists_norm_le_halfDisk_of_eLpNorm_fderiv_le`.
--
--   **Formalization Note** The $L^p$ norms are `eLpNorm … (ENNReal.ofReal p)` for Lebesgue measure restricted to $\{|z|<\rho,\ \operatorname{Im}z>0\}$, and finiteness is `< ⊤`. $Df$ is `fderiv ℝ f`. The hypothesis $D^2f\in L^p$ is stated directionwise: for every $e\in\mathbb C$, `eLpNorm (fderiv ℝ (fun z => fderiv ℝ f z e)) …` is finite. $C^1$ on $D^+_r$ is `ContDiffOn ℝ 1 f {z | ‖z‖ < r ∧ 0 ≤ z.im}`.
-- source:
--   Standard (Morrey's inequality); cf. D. Gilbarg and N. Trudinger, Elliptic Partial Differential Equations of Second Order, §7.8

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory
open scoped ContDiff ENNReal

/-- `C¹` up to the boundary line from `W^{2,p}` on a half-disk, `p > 2`. For `ρ > 0` put
`D⁺_ρ = {|z| < ρ, Im z ≥ 0}` and `D₀ = {|z| < ρ, Im z > 0}`. Let `f` be continuous on `D⁺_ρ` and
`C²` on `D₀`, with `Df` and `D²f` in `L^p(D₀)` (the latter directionwise: `D(Df(·) e) ∈ L^p(D₀)` for
every `e ∈ ℂ`). Then `f` is `C¹` on `{|z| < r, Im z ≥ 0}`, up to
the real axis, for every `r < ρ`. -/
theorem contDiffOn_one_halfDisk_of_eLpNorm_fderiv_fderiv_lt_top {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (p : ℝ) (hp : 2 < p)
    (ρ : ℝ) (f : ℂ → F) (hc : ContinuousOn f {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hs : ContDiffOn ℝ 2 f {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im})
    (h1 : eLpNorm (fderiv ℝ f) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) < ⊤)
    (h2 : ∀ e : ℂ, eLpNorm (fderiv ℝ (fun z => fderiv ℝ f z e)) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) < ⊤) :
    ∀ r < ρ, ContDiffOn ℝ 1 f {z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im} := by
  sorry

end FiniteEnergyPlane

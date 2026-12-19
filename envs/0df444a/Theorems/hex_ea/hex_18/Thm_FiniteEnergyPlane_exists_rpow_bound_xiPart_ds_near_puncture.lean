-- Prove2me | Theorems.hex_ea.hex_18.Thm_FiniteEnergyPlane_exists_rpow_bound_xiPart_ds_near_puncture
-- name    : FiniteEnergyPlane.exists_rpow_bound_xiPart_ds_near_puncture
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T10:13:05.273986+00:00
-- url     : https://prove2.me/theorems/ea189f2a-db57-5456-871a-3f2440090fd2
-- title:
--   Decay of the contact-plane part of the derivative at a nondegenerate puncture
-- statement:
--   For a field $J:\mathbb{R}^{2n+2}\to\operatorname{End}_{\mathbb{R}}(\mathbb{R}^{2n+2})$ let $\tilde J_J$ be the symplectization structure built from $J$ (the `Jtilde` of the setting). For $y\ne0$ put $W(y)=\tilde J_{\mathrm{id}}(y)-\tilde J_{0}(y)$, where $\mathrm{id}$ and $0$ are the constant fields; $W(y)$ is the projection onto the contact plane $\xi$ at the radial projection of $y$ along the Liouville and lifted Reeb directions.
--
--   Let $S=H^{-1}(1)\subset\mathbb{R}^{2n+2}$ be strictly star-shaped, $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, $z\in\mathbb{C}$, $r>0$, and let $u$ be a finite-energy $\tilde J_J$-holomorphic curve on the punctured disk $B(z,r)\setminus\{z\}$ (smooth, nonvanishing, $\tilde J_J$-holomorphic, with finite Hofer energy). Suppose $u$ has a nondegenerate end at $z$ over a periodic Reeb orbit $Q$ with sign $\varepsilon\in\{1,-1\}$ along the cylindrical coordinates $(s,t)\mapsto z+e^{-2\pi(s+it)}$ (exponential $C^0$ convergence to the trivial cylinder over $Q$). Put
--   $$\pi(\zeta)=W\bigl(u(\zeta)\bigr)\,\partial_s u(\zeta),$$
--   the contact-plane part of the derivative of $u$ in the real direction. Then there are $\delta>0$, a real number $\beta>0$ and $K$ such that for every $\zeta$ with $0<|\zeta-z|<\delta$:
--   $$\|\pi(\zeta)\|\le K\,\|u(\zeta)\|\,|\zeta-z|^{\beta-1},\qquad \|D\pi(\zeta)\|\le K\,\|u(\zeta)\|\,|\zeta-z|^{\beta-2}.$$
--
--   Role: with its companion statements, this gives `FiniteEnergyPlane.exists_real_rpow_bound_graphDbarJet_zero_section_near_puncture` (decay of the zero-section graph Cauchy–Riemann jet at a puncture, in the proof of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999)).
--
--   **Formalization Note**: the hypotheses are those of `FiniteEnergyPlane.exists_hasExpAsymptoticsEnd_cylEndAt_of_isNondegenerateEnd`: `IsStrictlyStarShapedLevel H`, `IsCompatibleXiStructure H J`, `IsFiniteEnergyCurve H J (ball z r \ {z}) u` and `IsNondegenerateEnd H u (cylEndAt z) Q ε` with `ε = 1 ∨ ε = -1`. $\pi$ is `fun ζ => (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V n)) (u ζ) - Jtilde H (fun _ => 0) (u ζ)) (fderiv ℝ u ζ 1)` and $D\pi$ is its `fderiv ℝ`. The exponent `β : ℝ` is real and the powers are `Real.rpow`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15); U. Hryniewicz, Fast finite-energy planes in symplectizations and applications, Trans. AMS 364 (2012), Section 2

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: decay of the contact-plane part of the
derivative at a nondegenerate puncture. Let `u` be a finite-energy `J̃`-holomorphic curve on the
punctured disk `B(z, r) \ {z}` with a nondegenerate end at `z` (sign `ε = ±1`) along the
cylindrical coordinates `cylEndAt z`. Let `π(ζ) = (J̃_{id} - J̃_0)(u ζ) (∂ₛu(ζ))` be the
contact-plane part of `∂ₛu` (`id` and `0` the constant fields). Then for some `δ > 0`, real
`β > 0` and `K`, at every `ζ` with `0 < |ζ - z| < δ`:
`‖π(ζ)‖ ≤ K ‖u ζ‖ |ζ - z|^(β - 1)` and `‖Dπ(ζ)‖ ≤ K ‖u ζ‖ |ζ - z|^(β - 2)`. -/
theorem exists_rpow_bound_xiPart_ds_near_puncture {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (z : ℂ) (r : ℝ) (hr : 0 < r)
    (hu : IsFiniteEnergyCurve H J (ball z r \ {z}) u) (Q : ReebOrbit H) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) (hnd : IsNondegenerateEnd H u (cylEndAt z) Q ε) :
    ∃ δ > (0 : ℝ), ∃ β : ℝ, 0 < β ∧ ∃ K : ℝ, ∀ ζ : ℂ, 0 < ‖ζ - z‖ → ‖ζ - z‖ < δ →
      ‖(Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V n)) (u ζ) - Jtilde H (fun _ => 0) (u ζ))
          (fderiv ℝ u ζ 1)‖ ≤ K * ‖u ζ‖ * ‖ζ - z‖ ^ (β - 1) ∧
      ‖fderiv ℝ (fun ζ' : ℂ => (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V n)) (u ζ') -
          Jtilde H (fun _ => 0) (u ζ')) (fderiv ℝ u ζ' 1)) ζ‖ ≤
        K * ‖u ζ‖ * ‖ζ - z‖ ^ (β - 2) := by
  sorry

end FiniteEnergyPlane

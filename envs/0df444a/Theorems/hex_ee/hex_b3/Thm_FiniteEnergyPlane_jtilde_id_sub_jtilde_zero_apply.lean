-- Prove2me | Theorems.hex_ee.hex_b3.Thm_FiniteEnergyPlane_jtilde_id_sub_jtilde_zero_apply
-- name    : FiniteEnergyPlane.jtilde_id_sub_jtilde_zero_apply
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T20:30:07.935046+00:00
-- url     : https://prove2.me/theorems/eeb37248-dcd5-541b-8802-d4fedd0d1568
-- title:
--   Explicit formula for the contact-plane projection in the symplectization
-- statement:
--   For a field $J:\mathbb{R}^{2n+2}\to\operatorname{End}_{\mathbb{R}}(\mathbb{R}^{2n+2})$ let $\tilde J_J$ be the symplectization structure built from $J$ (the `Jtilde` of the setting), and put $W(y)=\tilde J_{\mathrm{id}}(y)-\tilde J_{0}(y)$, where $\mathrm{id}$ and $0$ are the constant fields. Let $H:\mathbb{R}^{2n+2}\to\mathbb{R}$ be any function, $\lambda_0$ the Liouville form, $R$ the Reeb field of $H$, and $x=\mathrm{proj}_H(y)$ the radial projection. Then for all $y,v$:
--   $$W(y)\,v=v-\frac{dH(x)\,v}{dH(x)\,x}\,x-\lambda_0(x)(v)\,R(x).$$
--
--   Role: an explicit formula for the contact-plane part of a tangent vector in the symplectization, usable without unfolding the definition of `Jtilde`.
--
--   **Formalization Note** No hypothesis on $H$ or $y$ is needed. Division is Lean's (`a / 0 = 0`), consistent with the definition of `Jtilde`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (auxiliary statement)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Explicit form of the contact-plane projection `W(y) = J̃_{id}(y) - J̃_0(y)` (`id` and `0` the
constant fields). With `x = proj H y`, for every `y` and `v`:
`W(y) v = v - (dH(x) v / dH(x) x) x - λ₀(x)(v) R(x)`. -/
theorem jtilde_id_sub_jtilde_zero_apply {n : ℕ} (H : V n → ℝ) (y v : V n) :
    (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V n)) y - Jtilde H (fun _ => 0) y) v =
      v - (fderiv ℝ H (proj H y) v / fderiv ℝ H (proj H y) (proj H y)) • proj H y -
        liouville (proj H y) v • reeb H (proj H y) := by
  sorry

end FiniteEnergyPlane

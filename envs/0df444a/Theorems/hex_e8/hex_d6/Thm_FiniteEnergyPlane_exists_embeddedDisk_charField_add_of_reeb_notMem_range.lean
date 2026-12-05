-- Prove2me | Theorems.hex_e8.hex_d6.Thm_FiniteEnergyPlane_exists_embeddedDisk_charField_add_of_reeb_notMem_range
-- name    : FiniteEnergyPlane.exists_embeddedDisk_charField_add_of_reeb_notMem_range
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T21:31:49.223754+00:00
-- url     : https://prove2.me/theorems/e8d6f408-a900-52da-93b2-7e12bef7c0d7
-- title:
--   Embedded disks in a contact level with an exactly prescribed change of the characteristic field
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with Reeb field $R$, let $e:\mathbb{C}\to\mathbb{R}^4$ be smooth and embed the disk $|z|<\rho$ into $S$, let $1<\rho'<\rho$, and let $K\subset\{|z|<\rho'\}$ be compact with $R(e(z))\notin\operatorname{im}De(z)$ for $z\in K$. For a disk $f$ write $V_f$ for its characteristic field, $(ds\wedge dt)(V_f,\cdot)=f^*\lambda_0$.
--
--   Then there is $\varepsilon>0$ such that for every smooth $h:\mathbb{C}\to\mathbb{R}$ with support in $K$ and $|h|<\varepsilon$ there is a smooth map $e'$ with:
--
--   1. $e'$ embeds the disk $|z|<\rho'$ into $S$;
--   2. $e'=e$ outside $K$ and at every point where $h=0$;
--   3. $V_{e'}=V_e+(\partial_t h,\,-\partial_s h)$, that is $e'^*\lambda_0=e^*\lambda_0+dh$;
--   4. $\omega_0(\partial_s e',\partial_t e')=\omega_0(\partial_s e,\partial_t e)$ everywhere;
--   5. $R(e'(z))\notin\operatorname{im}De'(z)$ for $z\in K$.
--
--   So on a compact set where the Reeb field is transverse, the pulled-back contact form of an embedded disk can be changed by any small exact form, keeping the disk embedded, its area density, and the transversality. This is used to put a spanning disk into normal form near its singular point.
--
--   **Formalization Note** The disk conditions are `IsEmbeddedDisk H e ρ` and `IsEmbeddedDisk H e' ρ'`; the characteristic field is `charField`, and $\partial_s,\partial_t$ are `ds`, `dt`. The support condition is `tsupport h ⊆ K`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 4; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Prescribing an exact change of the characteristic field of an embedded disk on a compact set
where the Reeb field is transverse. Let `e` embed the disk of radius `ρ` into `S`, let `1 < ρ' < ρ`,
and let `K ⊆ ball 0 ρ'` be compact with `R(e z) ∉ im De(z)` for `z ∈ K`. There is `ε > 0` such that
for every smooth `h : ℂ → ℝ` supported in `K` with `|h| < ε` there is an embedded disk `e'` of radius
`ρ'` which equals `e` off `K` and wherever `h` vanishes, whose characteristic field is
`charField e + (∂ₜh, -∂ₛh)` (that is, `e'*λ₀ = e*λ₀ + dh`), whose `ω₀`-area density
`ω₀(∂ₛe', ∂ₜe')` equals that of `e`, and to which the Reeb field is still transverse on `K`. -/
theorem exists_embeddedDisk_charField_add_of_reeb_notMem_range (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ ρ' : ℝ) (he : IsEmbeddedDisk H e ρ)
    (hρ' : 1 < ρ') (hρρ' : ρ' < ρ) (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ')
    (hKR : ∀ z ∈ K, reeb H (e z) ∉ Set.range (fderiv ℝ e z)) :
    ∃ ε > 0, ∀ h : ℂ → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ K → (∀ z, |h z| < ε) →
      ∃ e' : ℂ → V 1, IsEmbeddedDisk H e' ρ' ∧ (∀ z ∉ K, e' z = e z) ∧
        (∀ z, h z = 0 → e' z = e z) ∧
        (∀ z, charField e' z = charField e z + (⟨dt h z, -ds h z⟩ : ℂ)) ∧
        (∀ z, omega0 (ds e' z) (dt e' z) = omega0 (ds e z) (dt e z)) ∧
        ∀ z ∈ K, reeb H (e' z) ∉ Set.range (fderiv ℝ e' z) := by
  sorry

end FiniteEnergyPlane

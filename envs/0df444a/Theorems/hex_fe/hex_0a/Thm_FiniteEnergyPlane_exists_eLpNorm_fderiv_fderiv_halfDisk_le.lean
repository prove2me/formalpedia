-- Prove2me | Theorems.hex_fe.hex_0a.Thm_FiniteEnergyPlane_exists_eLpNorm_fderiv_fderiv_halfDisk_le
-- name    : FiniteEnergyPlane.exists_eLpNorm_fderiv_fderiv_halfDisk_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T14:31:16.692368+00:00
-- url     : https://prove2.me/theorems/fe0acc1a-f691-52c7-af89-a52f8f13c5bd
-- title:
--   Uniform L^p second-derivative bounds up to a totally real boundary for pseudoholomorphic half-disks
-- statement:
--   Let $p>2$. Let $E$ be a finite-dimensional real vector space, $O\subseteq E$ open, $J_\nu\to J$ in $C^\infty_{loc}(O)$ smooth almost complex structures on $O$, and $L\subseteq E$ a linear subspace with $E=L\oplus J(x)L$ for all $x\in O\cap L$. For $\rho>0$ put
--   $$D^+_\rho=\{|z|<\rho,\ \operatorname{Im}z\ge0\},\qquad D^{+}_{\rho,0}=\{|z|<\rho,\ \operatorname{Im}z>0\}.$$
--   Let $N_0\in\mathbb N$ and, for $\nu\ge N_0$, let $u_\nu$ be $C^\infty$ on $D^+_\rho$ (up to the real axis), $J_\nu$-holomorphic on $D^+_{\rho,0}$, with values in a fixed compact $K_0\subseteq O$, with $u_\nu(z)\in L$ for real $z$, and with $\|Du_\nu\|_{L^p(D^+_{\rho,0})}\le C$ for a constant $C$ independent of $\nu$. Then for every $r<\rho$ there are $N$ and $C'$ such that
--   $$\|D^2u_\nu\|_{L^p(D^+_{r,0})}\le C'\qquad\text{for all }\nu\ge N.$$
--
--   Role: the uniform $W^{2,p}$ a priori estimate up to a totally real boundary for sequences of pseudoholomorphic half-disks; the condition $E=L\oplus J(x)L$ is assumed for the limit structure $J$ only. It is the boundary counterpart of the interior estimate `JHolomorphic.exists_eLpNorm_fderiv_fderiv_le`.
--
--   **Formalization Note** The $L^p$ norms are `eLpNorm … (ENNReal.ofReal p)` with respect to Lebesgue measure restricted to the open half-disks $\{|z|<\rho,\ \operatorname{Im}z>0\}$ and $\{|z|<r,\ \operatorname{Im}z>0\}$; $Du_\nu$ and $D^2u_\nu$ are `fderiv ℝ (u ν)` and `fderiv ℝ (fderiv ℝ (u ν))` (on these open sets they agree with the derivatives within $D^+_\rho$); $J_\nu$-holomorphy is `JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, §4 (boundary regularity); D. McDuff and D. Salamon, J-holomorphic Curves and Symplectic Topology, Appendix B.4

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal

/-- Uniform `L^p` bounds on second derivatives up to a totally real boundary, `p > 2`. Let
`J_ν → J` in `C^∞_loc` be smooth almost complex structures on an open set `O` of a
finite-dimensional real vector space `E`, and `L ⊆ E` a linear subspace with `E = L ⊕ J(x) L` for
every `x ∈ O ∩ L`. For `ρ > 0` put `D⁺_ρ = {|z| < ρ, Im z ≥ 0}` and `D₀ = {|z| < ρ, Im z > 0}`. Let
`u_ν`, for `ν ≥ N₀`, be `C^∞` on `D⁺_ρ` and `J_ν`-holomorphic on `D₀`, with values in a fixed compact
`K₀ ⊆ O`, with `u_ν(z) ∈ L` for real `z`, and with `‖Du_ν‖_{L^p(D₀)}` bounded uniformly in `ν`.
Then for every `r < ρ` there is `N` such that `‖D²u_ν‖_{L^p}` over `{|z| < r, Im z > 0}` is bounded
uniformly in `ν ≥ N`. -/
theorem exists_eLpNorm_fderiv_fderiv_halfDisk_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p) (J : E → E →L[ℝ] E)
    (Jν : ℕ → E → E →L[ℝ] E) (O K₀ : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E)))
    (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (ρ : ℝ) (u : ℕ → ℂ → E) (N₀ : ℕ) :
    let D : Set ℂ := {z | ‖z‖ < ρ ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < ρ ∧ 0 < z.im}
    (∀ ν ≥ N₀, ContDiffOn ℝ ∞ (u ν) D) →
    (∀ ν ≥ N₀, JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)) →
    (∀ ν ≥ N₀, Set.MapsTo (u ν) D K₀) → (∀ ν ≥ N₀, ∀ z ∈ D, z.im = 0 → u ν z ∈ L) →
    (∃ C : ℝ≥0, ∀ ν ≥ N₀,
      eLpNorm (fderiv ℝ (u ν)) (ENNReal.ofReal p) (volume.restrict D₀) ≤ C) →
    ∀ r < ρ, ∃ N : ℕ, ∃ C : ℝ≥0, ∀ ν ≥ N,
      eLpNorm (fderiv ℝ (fderiv ℝ (u ν))) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | ‖z‖ < r ∧ 0 < z.im}) ≤ C := by
  sorry

end FiniteEnergyPlane

-- Prove2me | Theorems.hex_e2.hex_66.Thm_FiniteEnergyPlane_exists_subseq_bound_iteratedFDerivWithin_halfBall_of_norm_fderiv_le
-- name    : FiniteEnergyPlane.exists_subseq_bound_iteratedFDerivWithin_halfBall_of_norm_fderiv_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T13:24:07.689482+00:00
-- url     : https://prove2.me/theorems/e266bb0a-6453-5490-9f9a-8e670ad130a8
-- title:
--   Uniform derivative bounds near a boundary point, along a subsequence, for pseudoholomorphic maps on a fixed half-disk with boundary on a surface transverse to the Reeb field
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, and $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, with associated almost complex structure $\tilde J$ on $\mathbb{R}^4\setminus\{0\}$. Let $e$ embed the disk of radius $\rho>1$ into $S$, let $K\subset B_\rho$ be a compact set of parameters on which the characteristic field of $e$ has no zero, and let $K'\subset\mathbb{R}^4\setminus\{0\}$ be compact. Fix $x_0\in\mathbb{R}$ and $C\in\mathbb{R}$, and write $D=\{\operatorname{Im}z\ge0,\ |z-x_0|<2\}$, $D^\circ=\{\operatorname{Im}z>0,\ |z-x_0|<2\}$.
--
--   Suppose that for all sufficiently large $k$ the map $v_k:\mathbb{C}\to\mathbb{R}^4$ is smooth on $D$, $\tilde J$-holomorphic on $D^\circ$, and
--   $$v_k(D)\subseteq K',\qquad v_k(x)\in e(K)\ \ (x\in\mathbb{R},\ |x-x_0|<2),\qquad \|Dv_k\|\le C\ \text{ on } D^\circ .$$
--   Then there are a strictly increasing $\psi:\mathbb{N}\to\mathbb{N}$ and $\delta>0$ such that for every $m\ge0$ there is $M$ with
--   $$\|D^m v_{\psi(j)}(z)\|\le M\qquad (\operatorname{Im}z\ge0,\ |z-x_0|<\delta)$$
--   for all sufficiently large $j$, the derivatives being taken within the closed upper half-plane $\overline{\mathbb{H}}$.
--
--   Role: local boundary part of uniform higher-derivative bounds for $\tilde J$-holomorphic maps with boundary on a surface transverse to the Reeb field; it only uses a fixed half-disk around the boundary point, so it applies to strips and other domains with straight boundary pieces.
--
--   **Formalization Note** Derivatives are `iteratedFDerivWithin ℝ m (v (ψ j)) {z | 0 ≤ z.im}`; $\|Dv\|$ is the operator norm of `fderiv ℝ v`. "For all sufficiently large $k$" is `∀ᶠ k in atTop`, separately for each hypothesis.
-- source:
--   Toward H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Section 3.3, proof of Theorem 32

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Uniform `C^m` bounds up to the boundary for `J̃`-holomorphic half-disks with boundary on
`e(K)`, along a subsequence. Let `e` embed the disk of radius `ρ` into `S`, let `K ⊆ B_ρ` be
compact with no zero of the characteristic field of `e`, and let `K' ⊆ ℝ²ⁿ⁺² \ {0}` be compact.
Suppose that for all large `k` the map `v k` is smooth on the closed half-disk
`{Im z ≥ 0, |z - x₀| < 2}`, `J̃`-holomorphic on its interior, maps it into `K'`, maps the real
segment `|x - x₀| < 2` into `e(K)`, and has `‖Dv k‖ ≤ C` on the interior. Then along a subsequence,
for some `δ > 0` and every `m`, the `m`-th derivatives within the closed upper half-plane are
bounded on `{Im z ≥ 0, |z - x₀| < δ}` uniformly in all large indices. -/
theorem exists_subseq_bound_iteratedFDerivWithin_halfBall_of_norm_fderiv_le (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℕ → ℂ → V 1) (x₀ : ℝ)
    (K' : Set (V 1)) (hK'c : IsCompact K') (hK'0 : K' ⊆ {y | y ≠ 0}) (C : ℝ)
    (hv : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (v k) {z : ℂ | 0 ≤ z.im ∧ ‖z - x₀‖ < 2})
    (hhol : ∀ᶠ k in atTop,
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z : ℂ | 0 < z.im ∧ ‖z - x₀‖ < 2} (v k))
    (hb : ∀ᶠ k in atTop, ∀ x : ℝ, |x - x₀| < 2 → v k x ∈ e '' K)
    (hmaps : ∀ᶠ k in atTop, Set.MapsTo (v k) {z : ℂ | 0 ≤ z.im ∧ ‖z - x₀‖ < 2} K')
    (hder : ∀ᶠ k in atTop, ∀ z : ℂ, 0 < z.im → ‖z - x₀‖ < 2 → ‖fderiv ℝ (v k) z‖ ≤ C) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ δ > 0, ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ j in atTop, ∀ z : ℂ, 0 ≤ z.im →
      ‖z - x₀‖ < δ → ‖iteratedFDerivWithin ℝ m (v (ψ j)) {z : ℂ | 0 ≤ z.im} z‖ ≤ M := by
  sorry

end FiniteEnergyPlane

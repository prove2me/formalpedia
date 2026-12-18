-- Prove2me | Theorems.hex_dc.hex_a5.Thm_FiniteEnergyPlane_jtilde_smul_of_pos
-- name    : FiniteEnergyPlane.jtilde_smul_of_pos
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T09:37:56.624086+00:00
-- url     : https://prove2.me/theorems/dca583ad-9aa5-5c72-941d-f27814615e6f
-- title:
--   Radial invariance of the symplectization structure
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^{2n+2}$ be a strictly star-shaped level and $J:\mathbb{R}^{2n+2}\to\operatorname{End}_{\mathbb{R}}(\mathbb{R}^{2n+2})$ any map (no compatibility, continuity or smoothness is assumed). Let $\tilde J$ be the symplectization structure built from $J$ (the `Jtilde` of the setting). Then for every $y\in\mathbb{R}^{2n+2}$ and every $c>0$,
--   $$\tilde J(c\,y)=\tilde J(y).$$
--
--   Role: the symplectization structure is invariant under the $\mathbb{R}$-action $y\mapsto e^{2a}y$ on $\mathbb{R}\times S\cong\mathbb{R}^{2n+2}\setminus\{0\}$ for an arbitrary field $J$; used for rescaling arguments near punctures (e.g. in the proof of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999)).
--
--   **Formalization Note**: $\tilde J$ is `Jtilde H J`, $S$ strictly star-shaped is `IsStrictlyStarShapedLevel H`, and the statement is `Jtilde H J (c • y) = Jtilde H J y` for `0 < c` (also for `y = 0`).
-- source:
--   U. Hryniewicz, Fast finite-energy planes in symplectizations and applications, Trans. AMS 364 (2012), Section 2.2; H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), Section 3

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- Hryniewicz (2014), § 2.2: the symplectization structure `J̃` built from any field `J` of
endomorphisms is invariant under the radial scaling `y ↦ c y`, `c > 0` (the `ℝ`-action on
`ℝ × S`); no compatibility of `J` is assumed. -/
theorem jtilde_smul_of_pos {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (y : V n) {c : ℝ} (hc : 0 < c) :
    Jtilde H J (c • y) = Jtilde H J y := by
  sorry

end FiniteEnergyPlane

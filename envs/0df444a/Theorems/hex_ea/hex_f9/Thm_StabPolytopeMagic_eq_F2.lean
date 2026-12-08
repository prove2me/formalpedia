-- Prove2me | Theorems.hex_ea.hex_f9.Thm_StabPolytopeMagic_eq_F2
-- name    : StabPolytopeMagic.eq_F2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:35:21.754589+00:00
-- url     : https://prove2.me/theorems/eaf9b70d-7316-55aa-99a0-fc3c28a2da8d
-- title:
--   Eq. (F2) (proof of Theorem 6) — $\mathrm{vrad}(\widetilde K_n^\circ)$ and $\mathrm{vrad}(K_n^\circ)$ are $\Omega(d/\log d)$
-- statement:
--   Let $d=2^n$ and $\widetilde K_n=\mathrm{conv}(K_n\cup-K_n)$. Then $\mathrm{vrad}(\widetilde K_n^\circ)=\Omega(d/\log d)$ and, since $\widetilde K_n^\circ\subseteq K_n^\circ$,
--   $$\mathrm{vrad}(K_n^\circ)=\Omega\Big(\frac{d}{\log d}\Big)\qquad(F2).$$
--   Explicitly, there is $c>0$ with $c\,d/\log d\le\mathrm{vrad}(\widetilde K_n^\circ)$ and $c\,d/\log d\le\mathrm{vrad}(K_n^\circ)$ for every $n\ge1$.
--
--   Differences from the source:
--   - encoding: geometry (balls, inradius, polar, volume, gauge, Gaussian vectors, facets) in the (d²−1)-dimensional real space of traceless Hermitian operators with the Hilbert–Schmidt inner product → the same objects in Coord n = EuclideanSpace ℝ {σ ≠ I} through the normalized Pauli coordinates X ↦ (Re Tr(P_σ X)/√d)_{σ≠I}; reason: this coordinate map is a linear isometry of the traceless Hermitian space onto ℝ^{d²−1} (Pauli orthogonality Tr(P_σP_τ) = dδ_{στ}), so every metric, volume-ratio, polar and face notion is transported unchanged
--   - reading: Eq. (F2) with O(·)/Ω(·) ("constants independent of the system size", p. 2) → explicit constants c, C > 0 chosen before n, with the bounds for every n ≥ 1; reason: the paper's asymptotic convention (p. 2); all quantities are positive and finite for n ≥ 1, so the uniform form is equivalent to the eventual one
--   - encoding: log d, log² d → Real.log d (natural logarithm) and (Real.log d)^2; reason: the base of the logarithm only changes the constants; log² d is the square of log d (page image)
-- source:
--   Z. Liu and Z.-W. Liu, arXiv:2609.03944v3, Eq. (F2) (proof of Theorem 6), p. 10

import Definitions.hex_b0.hex_49.Def_StabPolytopeMagic_StabilizerPolytope

set_option autoImplicit false

namespace StabPolytopeMagic

open MeasureTheory Filter Topology Matrix

/-- Eq. (F2) (proof of Theorem 6), arXiv:2609.03944v3, p. 10. `vrad(K̃_n°) = Ω(d/log d)` and, since
`K̃_n° ⊆ K_n°`, `vrad(K_n°) = Ω(d/log d)`; polars and volume radii in the traceless Hermitian
space. -/
theorem eq_F2 :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * (2 : ℝ) ^ n / Real.log ((2 : ℝ) ^ n) ≤ vrad (polar (Ktilde n)) ∧
      c * (2 : ℝ) ^ n / Real.log ((2 : ℝ) ^ n) ≤ vrad (polar (K n)) := by sorry

end StabPolytopeMagic

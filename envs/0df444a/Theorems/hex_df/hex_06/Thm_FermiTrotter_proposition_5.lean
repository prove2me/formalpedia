-- Prove2me | Theorems.hex_df.hex_06.Thm_FermiTrotter_proposition_5
-- name    : FermiTrotter.proposition_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:38:51.722532+00:00
-- url     : https://prove2.me/theorems/df06d814-eb15-5787-9567-ba5544c1801a
-- title:
--   Proposition 5 — the fermionic seminorm is the projected spectral norm $\|X\Pi_\eta\|$
-- statement:
--   For every number-preserving $X$ and $0\le\eta\le n$, $\|X\|_\eta=\max_{|\psi_\eta\rangle,|\varphi_\eta\rangle}|\langle\varphi_\eta|X|\psi_\eta\rangle|=\|X\Pi_\eta\|$ (Eq. (37)), where $\|\cdot\|$ is the spectral norm and $\Pi_\eta$ the orthogonal projection onto the η-electron subspace.
--
--   Differences from the source:
--   - encoding: max over the η-electron manifold (Eq. (33)) → real supremum ⨆ over the unit vectors of the η-electron subspace; reason: bounded and attained on the compact unit sphere when 0 ≤ η ≤ n, so it is the same maximum
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, Proposition 5 (p. 14)

import Mathlib
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic

open scoped Matrix ComplexOrder InnerProductSpace

namespace FermiTrotter

/-- **Proposition 5** (fermionic seminorm as a projected spectral norm, p. 14). For every
number-preserving `X` and `0 ≤ η ≤ n`,
`‖X‖_η = max_{|ψ_η⟩,|φ_η⟩} |⟨φ_η|X|ψ_η⟩| = ‖XΠ_η‖` (Eq. (37)), `‖·‖` the spectral norm. -/
theorem proposition_5 (n η : ℕ) (hη : η ≤ n) (X : Op n) (hX : IsNumberPreserving X) :
    seminorm η X = opNorm (X * etaProj n η) := by sorry

end FermiTrotter

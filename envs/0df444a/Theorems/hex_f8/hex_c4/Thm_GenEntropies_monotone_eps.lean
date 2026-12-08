-- Prove2me | Theorems.hex_f8.hex_c4.Thm_GenEntropies_monotone_eps
-- name    : GenEntropies.monotone_eps
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:56.746283+00:00
-- url     : https://prove2.me/theorems/f8c43478-5872-5281-b2a0-bf9e58a82e75
-- title:
--   $H^\epsilon_H(A|B)_\rho$ is non-decreasing in $\epsilon\in(0,1]$
-- statement:
--   For $\rho_{AB}\in\mathcal S_{\le}(\mathcal H_{AB})$ (positive semidefinite, $0<\operatorname{Tr}\rho\le1$) and $0<\varepsilon\le\varepsilon'\le1$: $H^\varepsilon_H(A|B)_\rho\le H^{\varepsilon'}_H(A|B)_\rho$.
--
--   Differences from the source:
--   - reading: H^ε_H is monotonically increasing in ε → HH ε ρ ≤ HH ε′ ρ for 0 < ε ≤ ε′ ≤ 1 and ρ_AB ∈ S≤(H_AB); reason: non-decreasing on the paper's range ε ∈ (0, 1] (Section 1.2, ε = 0 undefined in (5)); ρ ranges over the domain S≤ of D^ε_H in (5), on which (10) defines H^ε_H
--   - encoding: D^ε_H, D_min, D_max and the entropies as extended reals with the conventions of Eq. (5)-(14) left implicit → EReal values: D^ε_H = −∞ when no test is feasible and +∞ when the optimal type-II weight is 0; D_min = +∞ when √ρ√σ = 0; D_max = +∞ when no λ exists; smoothed and conditional entropies as sup/inf in EReal; reason: Lean convention; on every instance where the printed quantities are finite the values agree
-- source:
--   Dupuis, Krämer, Faist, Renes, Renner, Generalized Entropies, arXiv:1211.3141v2, Monotonicity in ε, Section 3.2 (p. 7)

import Mathlib
import Definitions.hex_61.hex_10.Def_GenEntropies_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MatrixMap Filter Topology

namespace GenEntropies

/-- Monotonicity in `ε`, arXiv:1211.3141v2, Section 3.2, p. 7: for `ρ_AB ∈ S≤(H_AB)` and
`0 < ε ≤ ε' ≤ 1`, `H^ε_H(A|B)_ρ ≤ H^{ε'}_H(A|B)_ρ`. -/
theorem monotone_eps {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) (hρ : IsSubState ρ) (ε ε' : ℝ) (hε : 0 < ε) (hεε' : ε ≤ ε')
    (hε' : ε' ≤ 1) : HH ε ρ ≤ HH ε' ρ := by sorry

end GenEntropies

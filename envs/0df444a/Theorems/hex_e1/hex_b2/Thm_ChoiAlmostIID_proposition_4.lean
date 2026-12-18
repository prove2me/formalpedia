-- Prove2me | Theorems.hex_e1.hex_b2.Thm_ChoiAlmostIID_proposition_4
-- name    : ChoiAlmostIID.proposition_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:46.541012+00:00
-- url     : https://prove2.me/theorems/e1b273ca-4031-5d12-a909-10ac8fc65090
-- title:
--   Proposition 4 (tail bound for product tests on a defect subspace), Eq. (83) — $\le2^m\binom mr d^r\eta^{t-r+1}$
-- statement:
--   Let $\mathcal H_1,\dots,\mathcal H_m$ be Hilbert spaces of the same dimension $d$, $|\theta_j\rangle\in\mathcal H_j$ unit vectors, and $T_j$ effects, $0\le T_j\le1_j$, with $\langle\theta_j|T_j|\theta_j\rangle\ge1-\eta$, where $0\le\eta\le1$. Let $R_S=\bigotimes_jR_{j,S}$ with $R_{j,S}=1_j-T_j$ for $j\in S$ and $T_j$ for $j\notin S$, fix integers $0\le r\le t\le m$, and let $\mathcal W=\operatorname{span}\{|\theta\rangle_{F^c}\otimes|\omega_F\rangle:F\subseteq[m],|F|\le r,|\omega_F\rangle\in\mathcal H_F\}$ (factors in their original order). Every state $\rho$ with $\operatorname{supp}(\rho)\subseteq\mathcal W$ obeys
--   $$\mathrm{Tr}\Big[\rho\sum_{S\subseteq[m],|S|>t}R_S\Big]\le2^m\binom mr d^r\eta^{t-r+1}.$$
--
--   Differences from the source:
--   - encoding: Hilbert spaces H_1, ..., H_m of the same dimension d → every H_j is C^iota for one finite type iota, d = |iota|; reason: any H_j is isometric to C^d by a choice of orthonormal basis, and the statement is invariant under such unitaries
--   - encoding: supp(rho) contained in W; Tr[...] (a real number) → range of rho contained in W; real part of the trace; reason: the support of a positive semidefinite operator is its range; the trace of rho times a PSD operator is real
-- source:
--   arXiv:2610.00442v1, Proposition 4, p. 17

import Mathlib
import Definitions.hex_22.hex_8c.Def_ChoiAlmostIID_Constructions

open Matrix Filter Topology
open scoped ComplexOrder ENNReal

namespace ChoiAlmostIID

/-- Proposition 4, Eqs. (80)-(83), pp. 17-18 (tail bound for product tests on a defect subspace):
`m` sites of the same dimension `d` (`ℂ^ι`, `d = |ι|`), unit vectors `|θ_j⟩`, effects
`0 ≤ T_j ≤ 1_j` with `⟨θ_j|T_j|θ_j⟩ ≥ 1 − η`, `0 ≤ η ≤ 1`, integers `0 ≤ r ≤ t ≤ m`. Every state
`ρ` with `supp(ρ) ⊆ 𝒲` obeys `Tr[ρ Σ_{S ⊆ [m], |S| > t} R_S] ≤ 2^m C(m, r) d^r η^{t−r+1}`. -/
theorem proposition_4 {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (θ : Fin m → ι → ℂ)
    (hθ : ∀ j, IsUnitVec (θ j)) (T : Fin m → Matrix ι ι ℂ) (hT0 : ∀ j, (T j).PosSemidef)
    (hT1 : ∀ j, (1 - T j).PosSemidef) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hθT : ∀ j, 1 - η ≤ (star (θ j) ⬝ᵥ (T j *ᵥ θ j)).re) (r t : ℕ) (hrt : r ≤ t) (htm : t ≤ m)
    (ρ : Matrix (Fin m → ι) (Fin m → ι) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (hsupp : LinearMap.range (Matrix.toLin' ρ) ≤ defectSpaceW θ r) :
    (Matrix.trace (ρ * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => t < S.card),
        productPOVM T S)).re ≤
      2 ^ m * (m.choose r : ℝ) * (Fintype.card ι : ℝ) ^ r * η ^ (t - r + 1) := by sorry

end ChoiAlmostIID

-- Prove2me | Theorems.hex_e0.hex_9e.Thm_BrandaoWitnessEnt_proposition_2
-- name    : BrandaoWitnessEnt.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:50:23.402343+00:00
-- url     : https://prove2.me/theorems/e09ef87d-4b0c-558e-909e-bdbe78fa9c26
-- title:
--   Proposition 2 — the witnessed entanglement $E$ is convex for every $C$
-- statement:
--   Let $r$ be a separability level and $C$ a set of operators such that $M=\mathcal W_r\cap C$ is compact, where $\mathcal W_r$ is the set of $r$-witnesses. Let $E(\rho)=\max\{0,-\inf_{W\in M}\operatorname{Re}\operatorname{Tr}(W\rho)\}$. For Hermitian $\rho_1,\dots,\rho_N$ and $p_i\ge0$ with $\sum_ip_i=1$,
--   $$E\Big(\sum_ip_i\rho_i\Big)\le\sum_ip_iE(\rho_i).$$
--
--   Differences from the source:
--   - reading: "for any choice of C", under the standing assumption that M = W ∩ C is compact (p. 3, footnote [31]) → hypothesis IsCompact (W_r ∩ C); reason: the paper assumes compactness of M for every witnessed quantity
--   - generalization: separability with respect to the fully separable states (r = 1) → every separability level r of Eq. (3) (witnesses positive on r-separable states); reason: r = 1 is the paper's statement; the paper defines the levels in Sec. II and uses them in Sec. IV (E^m)
--   - encoding: min over W ∈ M → sInf of {Re Tr(Wρ) | W ∈ M}; reason: the value set is bounded below for these sets, so the infimum is the paper's minimum; Lean's sInf ∅ = 0 gives E = 0, as max{0, −min ∅} does
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, Proposition 2, p. 5

import Mathlib
import Definitions.hex_34.hex_a5.Def_BrandaoWitnessEnt_Multipartite

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-- **Proposition 2** (p. 5, Eq. (22)). At every separability level `r` and for every set `C`
such that `M = W_r ∩ C` is compact, the witnessed entanglement `E_C` is convex:
`E_C(Σ_i p_i ρ_i) ≤ Σ_i p_i E_C(ρ_i)` for Hermitian `ρ_i` and `p_i ≥ 0` with `Σ_i p_i = 1`. -/
theorem proposition_2 {k : ℕ} (d : Fin k → ℕ) (r : ℕ) (C : Set (Op d))
    (hC : IsCompact ({W : Op d | IsRWitness r W} ∩ C)) {N : ℕ} (p : Fin N → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (ρ : Fin N → Op d)
    (hρ : ∀ i, (ρ i).IsHermitian) :
    witnessedEnt r C (∑ i, p i • ρ i) ≤ ∑ i, p i * witnessedEnt r C (ρ i) := by sorry

end BrandaoWitnessEnt

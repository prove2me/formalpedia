-- Prove2me | Theorems.hex_ec.hex_d4.Thm_RenyiGapFreeGirth_proposition_5_1
-- name    : RenyiGapFreeGirth.proposition_5_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:18.137486+00:00
-- url     : https://prove2.me/theorems/ecd404d1-d30e-57e7-93a5-296a88d92b32
-- title:
--   Proposition 5.1 (Size, girth, and prescribed indexing) of the fibre $V_\ell$ of $D(4\ell-3,256)$
-- statement:
--   For every integer $\ell\ge2$, let $\Gamma_\ell$ be the subgraph of $D(4\ell-3,256)$ induced by $V_\ell$. Then: (i) for every $v\in V_\ell$ and every colour $c\in\mathbb F_{256}$, the colour-$c$ neighbour of $v$ in $D(4\ell-3,256)$ belongs to $V_\ell$; (ii) $\Gamma_\ell$ is 256-regular and every vertex of $\Gamma_\ell$ is incident to exactly one edge of each of the 256 colours; (iii) $\mathrm{girth}\,\Gamma_\ell\ge4\ell+2$; (iv) the free coordinates give a bijection $V_\ell\cong\{P,L\}\times K^{3\ell-1}$, so $q_\ell=|V_\ell|=2\cdot256^{3\ell-1}=2^{24\ell-7}$ (94).
--
--   Differences from the source:
--   - encoding: K = F_256 with elements c_0, …, c_255; colours c ∈ F_256 → vertex coordinates and colours are indices j ∈ Fin 256 of c_j in the quotient ring of (38); reason: the paper fixes this enumeration of K; field operations are those of the presentation (38)
--   - reading: "the unique colour-c neighbour of v in D(4ℓ−3,256) also belongs to V_ℓ" → every neighbour w of v of colour c lies in V_ℓ; uniqueness and existence are stated inside Γ_ℓ in (ii); reason: the same content split over clauses (i) and (ii)
--   - encoding: girth (length of a shortest cycle) → SimpleGraph.egirth : ℕ∞; reason: an acyclic graph has girth ∞, consistent with ≥ 4ℓ+2
--   - encoding: the explicit indexing V_ℓ ≅ {P, L} × K^{3ℓ−1} with the lexicographic vertex order → bijectivity of v ↦ (class, free coordinates) plus the count of free positions 3ℓ−1; reason: the order itself is not a mathematical claim; the bijection and the counts are
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Proposition 5.1, p. 22

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_aa.hex_b2.Def_RenyiGapFreeGirth_Realization

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-- **Proposition 5.1 (Size, girth, and prescribed indexing)**, arXiv:2610.06533v1, p. 22.
For every integer `ℓ ≥ 2`, with `Γ_ℓ` the subgraph of `D(4ℓ − 3, 256)` induced by `V_ℓ`:
(i) for every `v ∈ V_ℓ` and every colour `c ∈ F₂₅₆`, the colour-`c` neighbour of `v` in
`D(4ℓ − 3, 256)` belongs to `V_ℓ`; (ii) `Γ_ℓ` is 256-regular and every vertex of `Γ_ℓ` is incident
to exactly one edge of each of the 256 colours; (iii) `girth Γ_ℓ ≥ 4ℓ + 2`; (iv) the free
coordinates give the indexing `V_ℓ ≅ {P, L} × K^{3ℓ−1}`, so `q_ℓ = |V_ℓ| = 2·256^{3ℓ−1} = 2^{24ℓ−7}`
(94). -/
theorem proposition_5_1 (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    (∀ v : Vtx (4 * ℓ - 3) (Fin 256), InFibre ℓ v → ∀ c : Fin 256, ∀ w,
        (DK ℓ).Adj v w → colour cK v w = cK c → InFibre ℓ w) ∧
    (∀ v : Vfib ℓ, Nat.card ((fibreGraph ℓ).neighborSet v) = 256 ∧
        ∀ c : Fin 256, ∃! w : Vfib ℓ, (fibreGraph ℓ).Adj v w ∧ colour cK v.1 w.1 = cK c) ∧
    (((4 * ℓ + 2 : ℕ) : ℕ∞) ≤ (fibreGraph ℓ).egirth) ∧
    Function.Bijective (fun v : Vfib ℓ => (v.1.1, fun p : FreeIdx ℓ => v.1.2 p.1)) ∧
    Fintype.card (FreeIdx ℓ) = 3 * ℓ - 1 ∧
    Fintype.card (Vfib ℓ) = 2 * 256 ^ (3 * ℓ - 1) ∧
    Fintype.card (Vfib ℓ) = 2 ^ (24 * ℓ - 7) := by sorry

end RenyiGapFreeGirth

-- Prove2me | Theorems.hex_fb.hex_a8.Thm_SeymourMFMC_Binary_claim_5_23
-- name    : SeymourMFMC.Binary.claim_5_23
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:53:16.309173+00:00
-- url     : https://prove2.me/theorems/fba8afce-2c25-5b93-836d-ee90f8e51ac1
-- title:
--   Seymour (5.23)
-- statement:
--   Let $\mathbf L$ be a minimal counterexample in the sense of (5.2)–(5.8) (the definition `MinCE`): a binary clutter with no $Q_6$ minor that does not pack, chosen with the minimality conditions of the paper, and write $\tau=\tau(\mathbf L)$. If $u_i\in U_i^*$, $u_j\in U_j^*$ ($Z_i\ne Z_j$) and $u_i\Rightarrow u_j$, then for each $B\in mb(\mathbf L)$, if $u_i\in B$ and $B\cap Z_i=\emptyset$ then $B\cap Z_j=\emptyset$.
--
--   **Formalization Note** Replicated clutters are expressed through weights; `MinCE` bundles the minimality conditions (5.2)–(5.8).
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, J. Combin. Theory Ser. B 23, 189-222, https://doi.org/10.1016/0095-8956(77)90031-4, p. 216, (5.23)

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit

namespace SeymourMFMC.Binary

/-- Seymour 1977, (5.23), p. 216: if `uᵢ ∈ Uᵢ*`, `uⱼ ∈ Uⱼ*` and `uᵢ ⇒ uⱼ`, then for each
`B ∈ mb(L)`, if `uᵢ ∈ B` and `B ∩ Zᵢ = ∅` then `B ∩ Zⱼ = ∅`. -/
theorem claim_5_23 {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi Zj : Finset α) (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj)
    (u v : α) (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (huv : Imp L Zi u v) :
    ∀ B ∈ mb L, u ∈ B → Disjoint B Zi → Disjoint B Zj := by sorry
end SeymourMFMC.Binary

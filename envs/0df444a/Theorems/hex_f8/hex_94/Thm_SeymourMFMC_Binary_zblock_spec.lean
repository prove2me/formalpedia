-- Prove2me | Theorems.hex_f8.hex_94.Thm_SeymourMFMC_Binary_zblock_spec
-- name    : SeymourMFMC.Binary.zblock_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:54:03.502926+00:00
-- url     : https://prove2.me/theorems/f8943d55-6d0c-58bf-98d1-09787b6f36d8
-- title:
--   Seymour p. 212: the partition of $Z$ into classes $Z_i$
-- statement:
--   Let $\mathbf L$ be a minimal counterexample in the sense of (5.2)–(5.8) (the definition `MinCE`): a binary clutter with no $Q_6$ minor that does not pack, chosen with the minimality conditions of the paper, and write $\tau=\tau(\mathbf L)$. For $z\in Z$ let $Z(z)=\langle z\rangle\cup\{y:y\to z\}$. Then:
--
--   1. there is $y\in Z$ with $y\to z$, $z\to y$, $Z(z)=\langle z\rangle\cup\langle y\rangle$ (a disjoint union) and $Z(y)=Z(z)$;
--   2. $Z(z)\subseteq Z$;
--   3. $Z(z')=Z(z)$ for $z'\in Z(z)$;
--   4. for $z'\in Z$, $z'\to z$ iff $z'\in Z(z)-\langle z\rangle$;
--   5. every $B\in mb(\mathbf L)$ meeting $Z(z)$ includes it.
--
--   These are the classes $Z_1,\dots,Z_p$ of the paper.
--
--   **Formalization Note** Replicated clutters are expressed through weights; `MinCE` bundles the minimality conditions (5.2)–(5.8).
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, J. Combin. Theory Ser. B 23, 189-222, https://doi.org/10.1016/0095-8956(77)90031-4, p. 212, partition of Z after (5.14)

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit

namespace SeymourMFMC.Binary

/-- Seymour 1977, p. 212 (after (5.14)): the partition of `Z` into classes `Zᵢ`, each the union
of two points. For `z ∈ Z` there is `y ∈ Z` with `y → z` and `z → y`, and the class of `z` is
`⟨z⟩ ∪ ⟨y⟩`; the classes partition `Z`; for `z, z' ∈ Z`, `z' → z` iff `z'` lies in the class of
`z` but not in `⟨z⟩`; and a member of `mb(L)` meeting a class includes it. -/
theorem zblock_spec {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (z : α) (hz : z ∈ Zset L) :
    (∃ y ∈ Zset L, Arrow L y z ∧ Arrow L z y ∧ Zblock L z = point L z ∪ point L y ∧
        Disjoint (point L z) (point L y) ∧ Zblock L y = Zblock L z) ∧
      Zblock L z ⊆ Zset L ∧
      (∀ z' ∈ Zblock L z, Zblock L z' = Zblock L z) ∧
      (∀ z' ∈ Zset L, (Arrow L z' z ↔ z' ∈ Zblock L z ∧ z' ∉ point L z)) ∧
      (∀ B ∈ mb L, (B ∩ Zblock L z).Nonempty → Zblock L z ⊆ B) := by sorry
end SeymourMFMC.Binary

-- Prove2me | Theorems.hex_fc.hex_4c.Thm_FullHolant_Supplement_lemma_F_6_7_A4_S4
-- name    : FullHolant.Supplement.lemma_F_6_7_A4_S4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:41:03.007393+00:00
-- url     : https://prove2.me/theorems/fc4c0aea-3e61-54d8-ba2c-5b5a7026bb5b
-- title:
--   Lemma F.6.7 (items 2 and 3) — index-two subgroups and involutions in $A_4$ and $S_4$
-- statement:
--   Let $S_4$ be the symmetric group on four letters and $A_4$ its alternating subgroup.
--
--   1. $A_4$ has no subgroup of index two.
--   2. The unique subgroup of index two of $S_4$ is $A_4$.
--   3. Every involution of $S_4$ (an element $g \neq 1$ with $g^2 = 1$) is a transposition (support of size $2$) or a double transposition (support of size $4$). Precisely the double transpositions belong to $A_4$.
--
--   The classification of finite transfer groups uses these facts in the height-one mountain analysis. They exclude the tetrahedral and octahedral types, or identify their rotation subgroups.
--
--   **Formalization Note.** $S_4$ is `Equiv.Perm (Fin 4)` and $A_4$ is `alternatingGroup (Fin 4)`. Transpositions and double transpositions are identified by support size $2$ and $4$. The centralizer clause of item 2 is not included.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Lemma F.6.7, item 2 (first clause) and item 3, p.F-29 (PDF p.47).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

open Equiv

/-- **Lemma F.6.7, items 2 and 3.** `A₄` has no index-two subgroup; the unique index-two subgroup
of `S₄` is `A₄`; every involution of `S₄` is a transposition or a double transposition, and precisely
the double transpositions lie in `A₄`. -/
theorem lemma_F_6_7_A4_S4 :
    (∀ H : Subgroup (alternatingGroup (Fin 4)), H.index ≠ 2) ∧
    (∀ G : Subgroup (Perm (Fin 4)), G.index = 2 → G = alternatingGroup (Fin 4)) ∧
    (∀ g : Perm (Fin 4), g * g = 1 → g ≠ 1 →
      (g.support.card = 2 ∨ g.support.card = 4) ∧
      (g ∈ alternatingGroup (Fin 4) ↔ g.support.card = 4)) := by sorry

end FullHolant.Supplement

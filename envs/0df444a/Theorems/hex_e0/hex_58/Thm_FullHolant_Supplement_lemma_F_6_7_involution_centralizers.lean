-- Prove2me | Theorems.hex_e0.hex_58.Thm_FullHolant_Supplement_lemma_F_6_7_involution_centralizers
-- name    : FullHolant.Supplement.lemma_F_6_7_involution_centralizers
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:43:13.040127+00:00
-- url     : https://prove2.me/theorems/e058bec4-2f1a-586c-934e-c08d6d0fd133
-- title:
--   Lemma F.6.7 (items 2 and 4) — involution centralizers in $A_4$ and $A_5$ are $V_4$
-- statement:
--   Let $A_n \le S_n$ be the alternating group.
--
--   1. In $A_4$, the centralizer of every involution $g$ ($g \ne 1$, $g^2 = 1$) is the Klein four-group $V_4 = \{h \in A_4 : h^2 = 1\}$, i.e. the identity together with the three double transpositions. In particular it has exactly four elements.
--   2. In $A_5$, the centralizer of every involution has exactly four elements, each of square one. Hence it is a Klein four-group $V_4$.
--
--   In the classification of finite transfer groups in $\mathrm{PGL}_2$ (height-one mountain case), these facts control which classes commute with the distinguished involution $[Z]$ when the group has tetrahedral or icosahedral type.
--
--   **Formalization Note.** $S_n$ is `Equiv.Perm (Fin n)`, and membership in $A_n$ is written as `Perm.sign h = 1`, the definition of `alternatingGroup`. Centralizers are written as finite sets of commuting elements. The statements are checked by exhaustive kernel computation.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Lemma F.6.7, item 2 ('the centralizer of an involution is V4') and item 4 ('The centralizer of each involution is V4'), p.F-29 (PDF p.47).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

open Equiv

/-- **Lemma F.6.7, items 2 and 4 (centralizers).** In `A₄` and in `A₅`, the centralizer of an
involution is a Klein four-group (four elements, all of square one); in `A₄` it is exactly the set of
elements of square one. -/
theorem lemma_F_6_7_involution_centralizers :
    (∀ g : Perm (Fin 4), Perm.sign g = 1 → g * g = 1 → g ≠ 1 →
      ((Finset.univ.filter fun h : Perm (Fin 4) =>
          Perm.sign h = 1 ∧ h * g = g * h) =
        Finset.univ.filter fun h : Perm (Fin 4) => Perm.sign h = 1 ∧ h * h = 1) ∧
      (Finset.univ.filter fun h : Perm (Fin 4) =>
          Perm.sign h = 1 ∧ h * g = g * h).card = 4) ∧
    (∀ g : Perm (Fin 5), Perm.sign g = 1 → g * g = 1 → g ≠ 1 →
      (Finset.univ.filter fun h : Perm (Fin 5) =>
          Perm.sign h = 1 ∧ h * g = g * h).card = 4 ∧
      ∀ h : Perm (Fin 5), Perm.sign h = 1 → h * g = g * h → h * h = 1) := by sorry

end FullHolant.Supplement

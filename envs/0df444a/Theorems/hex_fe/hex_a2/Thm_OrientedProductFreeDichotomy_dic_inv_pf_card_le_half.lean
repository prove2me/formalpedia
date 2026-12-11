-- Prove2me | Theorems.hex_fe.hex_a2.Thm_OrientedProductFreeDichotomy_dic_inv_pf_card_le_half
-- name    : OrientedProductFreeDichotomy.dic_inv_pf_card_le_half
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:42:58.575672+00:00
-- url     : https://prove2.me/theorems/fea2927f-faff-53a8-a385-894f18b08340
-- title:
--   Dic inv pf card le half: Theorem 22 (End-to-End Generalized Dicyclic 1/4-Density Upper Bound, Theorem 4.1(2)):
-- statement:
--   Theorem 22 (End-to-End Generalized Dicyclic 1/4-Density Upper Bound, Theorem 4.1(2)):
--       For any finite abelian group `A` on `Fin n` with involution `z` (`z^2 = 1`) and
--       any oriented product-free `S : Fin n × Bool → Bool` in `Dic(A, z)`,
--       `2 * (cardFin U + cardFin V) ≤ n` (equivalently `4 * |S| ≤ 2n = |Dic(A, z)|`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OrientedProductFreeDichotomy.dic_inv_pf_card_le_half` from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L1448-L1557

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.dic_inv_pf_card_le_half {n : Nat} (Aops : AbGroupOps (Fin n)) (z : Fin n)
    (hz2 : Aops.mul z z = Aops.one) (S : Fin n × Bool → Bool)
    (hInvPF : IsInvPF (dicOps Aops z hz2) (fun x => S x = true)) :
    let U : Fin n → Bool := fun a => S (a, false)
    let V : Fin n → Bool := fun a => S (a, true)
    2 * (cardFin U + cardFin V) ≤ n := by sorry

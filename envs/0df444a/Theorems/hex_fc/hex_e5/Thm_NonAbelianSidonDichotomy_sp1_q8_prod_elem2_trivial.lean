-- Prove2me | Theorems.hex_fc.hex_e5.Thm_NonAbelianSidonDichotomy_sp1_q8_prod_elem2_trivial
-- name    : NonAbelianSidonDichotomy.sp1_q8_prod_elem2_trivial
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:45:38.285925+00:00
-- url     : https://prove2.me/theorems/fce5832d-9554-5e4b-b116-76c45da616f9
-- title:
--   Sp1 q8 prod elem2 trivial: Theorem 21: Sufficiency Direction of Theorem 5.1(2):
-- statement:
--   Theorem 21: Sufficiency Direction of Theorem 5.1(2):
--       For ANY elementary abelian 2-group E (abelian with e^2 = 1), Q_8 x E has sigma_SP = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianSidonDichotomy.sp1_q8_prod_elem2_trivial` from `lean/NonAbelianSidonDichotomy.lean` (`ARR-2026-6FBAMYYPW39E3VW3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Prod", AIRR.SCIENCE record ARR-2026-6FBAMYYPW39E3VW3, https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/ — lean/NonAbelianSidonDichotomy.lean#L2438-L2451

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem NonAbelianSidonDichotomy.sp1_q8_prod_elem2_trivial {E : Type} (Eops : AbGroupOps E)
    (he2 : ∀ e : E, Eops.mul e e = Eops.one) :
    ∀ x y : Fin 8 × E,
      (prodOps q8Ops Eops.toGroupOps).mul x y ≠ (prodOps q8Ops Eops.toGroupOps).mul y x →
      (prodOps q8Ops Eops.toGroupOps).mul x x = (prodOps q8Ops Eops.toGroupOps).mul y y := by sorry

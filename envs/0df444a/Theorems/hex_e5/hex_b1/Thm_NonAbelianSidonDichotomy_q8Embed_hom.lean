-- Prove2me | Theorems.hex_e5.hex_b1.Thm_NonAbelianSidonDichotomy_q8Embed_hom
-- name    : NonAbelianSidonDichotomy.q8Embed_hom
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:45:32.469991+00:00
-- url     : https://prove2.me/theorems/e5b149bb-20f3-5d20-b2c6-d5beb43a6dac
-- title:
--   Q8 Embed hom: Helper: Q_8 multiplication table matches q8Embed for any quaternion generators (i, j, k, c)
-- statement:
--   Helper: Q_8 multiplication table matches q8Embed for any quaternion generators (i, j, k, c).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianSidonDichotomy.q8Embed_hom` from `lean/NonAbelianSidonDichotomy.lean` (`ARR-2026-6FBAMYYPW39E3VW3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Prod", AIRR.SCIENCE record ARR-2026-6FBAMYYPW39E3VW3, https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/ — lean/NonAbelianSidonDichotomy.lean#L1976-L2003

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem NonAbelianSidonDichotomy.q8Embed_hom {G : Type} (Gops : GroupOps G) (i j : G)
    (hc_cent : IsCentral Gops (Gops.mul i i))
    (hc2 : Gops.mul (Gops.mul i i) (Gops.mul i i) = Gops.one)
    (hj2 : Gops.mul j j = Gops.mul i i)
    (hk2 : Gops.mul (Gops.mul i j) (Gops.mul i j) = Gops.mul i i)
    (hji : Gops.mul j i = Gops.mul (Gops.mul i j) (Gops.mul i i))
    (hik : Gops.mul i (Gops.mul i j) = Gops.mul j (Gops.mul i i))
    (hki : Gops.mul (Gops.mul i j) i = j)
    (hjk : Gops.mul j (Gops.mul i j) = i)
    (hkj : Gops.mul (Gops.mul i j) j = Gops.mul i (Gops.mul i i)) :
    ∀ a b : Fin 8,
      q8Embed Gops i j (q8Ops.mul a b) = Gops.mul (q8Embed Gops i j a) (q8Embed Gops i j b) := by sorry

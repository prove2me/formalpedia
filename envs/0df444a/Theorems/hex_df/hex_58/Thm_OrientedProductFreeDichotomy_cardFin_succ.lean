-- Prove2me | Theorems.hex_df.hex_58.Thm_OrientedProductFreeDichotomy_cardFin_succ
-- name    : OrientedProductFreeDichotomy.cardFin_succ
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:45:20.070625+00:00
-- url     : https://prove2.me/theorems/df58392b-dfb9-5609-bf42-ef05ccd737b6
-- title:
--   Card Fin succ (ARR-2026-107NRVNAE89SD8PE)
-- statement:
--   Formalized theorem `OrientedProductFreeDichotomy.cardFin_succ` from **Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Separation, and Asymptotic Density Dichotomies** (`ARR-2026-107NRVNAE89SD8PE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L778-L782

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.cardFin_succ {m : Nat} (P : Fin (m + 1) → Bool) :
    cardFin P = cardFin (fun x : Fin m => P ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) +
      boolToNat (P ⟨m, Nat.lt_succ_self m⟩) := by sorry

-- Prove2me | Theorems.hex_eb.hex_10.Thm_OrientedProductFreeDichotomy_cardFinAux_castSucc
-- name    : OrientedProductFreeDichotomy.cardFinAux_castSucc
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:44:33.591482+00:00
-- url     : https://prove2.me/theorems/eb1074d3-8d49-54e6-a4d9-2c71679a5478
-- title:
--   Card Fin Aux cast Succ (ARR-2026-107NRVNAE89SD8PE)
-- statement:
--   Formalized theorem `OrientedProductFreeDichotomy.cardFinAux_castSucc` from **Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Separation, and Asymptotic Density Dichotomies** (`ARR-2026-107NRVNAE89SD8PE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L769-L776

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.cardFinAux_castSucc {m : Nat} (P : Fin (m + 1) → Bool) :
    ∀ (k : Nat) (hk : k ≤ m),
      cardFinAux (fun x : Fin m => P ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) k hk =
        cardFinAux P k (Nat.le_succ_of_le hk) := by sorry

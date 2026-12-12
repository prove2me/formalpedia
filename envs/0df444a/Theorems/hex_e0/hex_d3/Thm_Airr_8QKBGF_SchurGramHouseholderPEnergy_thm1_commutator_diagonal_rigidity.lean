-- Prove2me | Theorems.hex_e0.hex_d3.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_thm1_commutator_diagonal_rigidity
-- name    : Airr_8QKBGF.SchurGramHouseholderPEnergy.thm1_commutator_diagonal_rigidity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:54:08.487803+00:00
-- url     : https://prove2.me/theorems/e0d3e49c-a516-559f-8ef0-361919e3f4d6
-- title:
--   Thm1 commutator diagonal rigidity: **Theorem 1(b) (Diagonal Rigidity `P_{0,0} = P_{k,k}`):**
-- statement:
--   **Theorem 1(b) (Diagonal Rigidity `P_{0,0} = P_{k,k}`):**
--   Under zero leakage (`L_0 = 0`), `(P_{0,0} - P_{k,k}) * P_{0,k} = 0` identically.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8QKBGF.SchurGramHouseholderPEnergy.thm1_commutator_diagonal_rigidity` from `lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-57KTSAGX2V8QKBGF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and", AIRR.SCIENCE record ARR-2026-57KTSAGX2V8QKBGF, https://airr.science/papers/ARR-2026-57KTSAGX2V8QKBGF/ — lean/SchurGramHouseholderPEnergy.lean#L143-L157

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem Airr_8QKBGF.SchurGramHouseholderPEnergy.thm1_commutator_diagonal_rigidity {d : Nat}
    (a b c : Fin d → Int)
    (horth : dotFin (fun r => a r + c r) b = 0)
    (hcomm : ∀ r s : Fin d, (a r - c r) * b s = (a s - c s) * b r) :
    (normSqFin a - normSqFin c) * normSqFin b = 0 := by sorry

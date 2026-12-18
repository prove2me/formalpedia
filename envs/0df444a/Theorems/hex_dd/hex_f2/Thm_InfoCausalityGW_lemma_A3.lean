-- Prove2me | Theorems.hex_dd.hex_f2.Thm_InfoCausalityGW_lemma_A3
-- name    : InfoCausalityGW.lemma_A3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:05.939893+00:00
-- url     : https://prove2.me/theorems/ddf21a5e-5bab-542b-99df-359de07e821a
-- title:
--   Lemma A3 — Alice completions: I_mm22(P) ≤ 1 − p^A_1 on GW_{m−2}
-- statement:
--   For $P\in GW_{m-2}$ in the $(m,m,2,2)$ scenario, $I_{mm22}(P)\le1-p^A_1$.
--
--   Differences from the source:
--   - encoding: P ∈ GW_{m−2} (m implicit) → hypothesis 2 ≤ m; reason: GW_{m−2} needs m − 2 ≥ 0; same instances as the paper's (m, m, 2, 2) scenarios with GW_{m−2} defined
--   - encoding: inputs x, y ∈ {1, …, m} (Sec. IV) → inputs Fin m, index i read as the label i + 1; reason: relabelling; same instances
--   - encoding: marginals pA(a|x), pB(b|y) → margA / margB: averages over the other party's input of the summed table; reason: equal to the marginals for non-signalling behaviours, the only ones the statement uses
-- source:
--   arXiv:2610.06604v1, Lemma A3, p. 16

import Mathlib
import Definitions.hex_cb.hex_da.Def_InfoCausalityGW_Ghostworld
import Definitions.hex_e2.hex_c0.Def_InfoCausalityGW_Examples

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Lemma A3** (Alice completions; arXiv:2610.06604v1, p. 16). For `P ∈ GW_{m−2}` in the
`(m, m, 2, 2)` scenario, `I_mm22(P) ≤ 1 − p^A_1`. -/
theorem lemma_A3 (m : ℕ) (hm : 2 ≤ m) (P : Behavior (Fin m) (Fin m) (Fin 2) (Fin 2))
    (hP : P ∈ (GW (m - 2) : Set (Behavior (Fin m) (Fin m) (Fin 2) (Fin 2)))) :
    Imm22 m P ≤ 1 - margA P 0 ⟨0, by omega⟩ := by sorry

end InfoCausalityGW

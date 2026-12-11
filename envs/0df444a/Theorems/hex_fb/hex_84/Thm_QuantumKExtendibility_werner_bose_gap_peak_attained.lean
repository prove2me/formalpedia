-- Prove2me | Theorems.hex_fb.hex_84.Thm_QuantumKExtendibility_werner_bose_gap_peak_attained
-- name    : QuantumKExtendibility.werner_bose_gap_peak_attained
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:26:51.562078+00:00
-- url     : https://prove2.me/theorems/fb849532-4c62-5152-85df-e2fcb450409d
-- title:
--   Werner bose gap peak attained: Exact equality at the peak k = d - 1
-- statement:
--   Exact equality at the peak k = d - 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumKExtendibility.werner_bose_gap_peak_attained` from `src/lean/QuantumKExtendibility.lean` (`ARR-2026-22A49K073S94EVV0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum k-Extendibility Geometry: Pure-State Fidelity and Multi-Phase Robustness Diagrams, Second-Order Trace-Distance Transitions, Bose-Symmetric Separat", AIRR.SCIENCE record ARR-2026-22A49K073S94EVV0, https://airr.science/papers/ARR-2026-22A49K073S94EVV0/ — src/lean/QuantumKExtendibility.lean#L510-L515

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem QuantumKExtendibility.werner_bose_gap_peak_attained (d : Nat) (hd : 3 ≤ d) :
    (d - 1) * (Nat.min (d - 1) (d - 1) - 1) = (d - 1) * (d - 2) := by sorry

-- Prove2me | Theorems.hex_f3.hex_81.Thm_QuantumChannelDiscrimination_wh_multicopy_parity_cancellation
-- name    : QuantumChannelDiscrimination.wh_multicopy_parity_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:04:22.376001+00:00
-- url     : https://prove2.me/theorems/f3812ae0-7274-5e0e-9b9c-11fe8dc6ed0e
-- title:
--   Wh multicopy parity cancellation (ARR-2026-7RJ8VSDGKK8VJRWE)
-- statement:
--   Formalized theorem `QuantumChannelDiscrimination.wh_multicopy_parity_cancellation` from **Exact Quantum Channel Discrimination Geometry: Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.-Entangled Covariant Hierarchies, Odd-Subset Multi-Copy Rigidity, Pauli Ceilings, and Unambiguous Separations** (`ARR-2026-7RJ8VSDGKK8VJRWE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumChannelDiscrimination.lean` (`ARR-2026-7RJ8VSDGKK8VJRWE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Channel Discrimination Geometry: Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.-Entangled Covariant Hierarchies, Odd-Su", AIRR.SCIENCE record ARR-2026-7RJ8VSDGKK8VJRWE, https://airr.science/papers/ARR-2026-7RJ8VSDGKK8VJRWE/ — src/lean/QuantumChannelDiscrimination.lean#L280-L290

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem QuantumChannelDiscrimination.wh_multicopy_parity_cancellation : ∀ (k : Nat),
    (k % 2 = 0 → 1 - altSign k = 0) ∧ (k % 2 = 1 → 1 - altSign k = 2) := by sorry

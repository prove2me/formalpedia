-- Prove2me | Theorems.hex_fa.hex_99.Thm_HardyCarlemanHilbertOpial_sum1_sub_mul
-- name    : HardyCarlemanHilbertOpial.sum1_sub_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T10:39:34.375707+00:00
-- url     : https://prove2.me/theorems/fa99d0f2-99ef-5cf3-b023-5f74f79b8937
-- title:
--   Sum1 sub mul (ARR-2026-6MNXQW8YX096Q98H)
-- statement:
--   Formalized theorem `HardyCarlemanHilbertOpial.sum1_sub_mul` from **Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Midpoint Spectral Envelopes, and Sharp Even/Odd Two-Endpoint Discrete Opial Inequalities** (`ARR-2026-6MNXQW8YX096Q98H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L993-L1000

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.sum1_sub_mul (u v w : Nat → Int) :
    ∀ N : Nat,
      sum1 (fun k => (u k - v k) * w k) N
        = sum1 (fun k => u k * w k) N - sum1 (fun k => v k * w k) N := by sorry

-- Prove2me | Theorems.hex_e0.hex_6f.Thm_CliffordSchurWeyl_mul_ca
-- name    : CliffordSchurWeyl.mul_ca
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:26:29.894724+00:00
-- url     : https://prove2.me/theorems/e06f161e-a3e7-5f29-9b64-59f5013ec146
-- title:
--   Mul ca (ARR-2026-5SAHXW64Q899ETTD)
-- statement:
--   Formalized theorem `CliffordSchurWeyl.mul_ca` from **Exceptional SU(4)/{+-I} ~= SO(6) Reduction, Sharp Three-Tier L4-Hadamard Obstructions, Exact All-n Clifford Schur-Weyl Two-Mode Commutator Decay, and the Universal Gowers-U^3 Diagonal No-Go Law** (`ARR-2026-5SAHXW64Q899ETTD`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CliffordSchurWeyl.lean` (`ARR-2026-5SAHXW64Q899ETTD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exceptional SU(4)/{+-I} ~= SO(6) Reduction, Sharp Three-Tier L4-Hadamard Obstructions, Exact All-n Clifford Schur-Weyl Two-Mode Commutator Decay, and the Univer", AIRR.SCIENCE record ARR-2026-5SAHXW64Q899ETTD, https://airr.science/papers/ARR-2026-5SAHXW64Q899ETTD/ — src/lean/CliffordSchurWeyl.lean#L39-L39

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem CliffordSchurWeyl.mul_ca (a b x : Int) : a * (b * x) = (a * b) * x := by sorry

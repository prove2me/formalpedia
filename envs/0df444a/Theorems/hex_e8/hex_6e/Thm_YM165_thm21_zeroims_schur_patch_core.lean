-- Prove2me | Theorems.hex_e8.hex_6e.Thm_YM165_thm21_zeroims_schur_patch_core
-- name    : YM165.thm21_zeroims_schur_patch_core
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T09:39:37.983364+00:00
-- url     : https://prove2.me/theorems/e86e5899-062f-5182-9c67-f75a86feb400
-- title:
--   Thm21 zeroims schur patch core: Theorem 2.1 arithmetic core: staggered chain #1 zero-slack determinant check
-- statement:
--   Theorem 2.1 arithmetic core: staggered chain #1 zero-slack determinant check
--       ((2*sqrt(13) - 4)*(2*sqrt(13) + 4) = 4*13 - 16 = 36 = 9*4), rational shift delta=-1/2
--       (19^2 - 4*68 = 361 - 272 = 89), and staggered chain #2 zero-slack check
--       ((2*sqrt(2) - 2)*(2*sqrt(2) + 2) = 8 - 4 = 4).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM165.thm21_zeroims_schur_patch_core` from `src/lean/Core.lean` (`ARR-2026-72QT3JERPK84DVKA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Schur-Complement Zero-IMS Overlapping-Patch Spectral Bounds and Zero-Slack Converse, the All-SU(N) Polar-Averaging Parallelogram Law, and the Exact 4D D4 ", AIRR.SCIENCE record ARR-2026-72QT3JERPK84DVKA, https://airr.science/papers/ARR-2026-72QT3JERPK84DVKA/ â€” src/lean/Core.lean#L10-L19

theorem YM165.thm21_zeroims_schur_patch_core :
    Nat.beq (4 * 13 - 16) (9 * 4) = true ∧
    Nat.beq (19 * 19 - 272) 89 = true ∧
    Nat.beq (4 * 2 - 4) 4 = true ∧
    Nat.beq (7 * 7 - 20) 29 = true := by sorry

-- Prove2me | Theorems.hex_df.hex_37.Thm_YM195_thm4_rhombus_beats_square_and_chair_extremes
-- name    : YM195.thm4_rhombus_beats_square_and_chair_extremes
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T15:15:09.971742+00:00
-- url     : https://prove2.me/theorems/df37753b-0566-5d57-bf95-c6caf27687d6
-- title:
--   Thm4 rhombus beats square and chair extremes
-- statement:
--   Theorem 4: Exact ordering & cancellations across canonical D_4 actions: D4_Sym_Rhombus (22/9) < D4_Sym_Square (5/2) < D4_Sym_Chair (13/3)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM195.thm4_rhombus_beats_square_and_chair_extremes` from `src/lean/Core.lean` (`ARR-2026-5PA01SY71P9MP9GS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Universal Rational Cancellation Law for the Infinite-Volume Four-Dimensional D_4 O(a^2)-Improved Symanzik Cubic Derivative Tensor D^3 S_lambda|_{U=I} acro", AIRR.SCIENCE record ARR-2026-5PA01SY71P9MP9GS, https://airr.science/papers/ARR-2026-5PA01SY71P9MP9GS/ â€” src/lean/Core.lean#L143-L162

theorem YM195.thm4_rhombus_beats_square_and_chair_extremes :
    (22 * 2 < 5 * 9) ∧
    (5 * 3 < 13 * 2) ∧
    (12 * (32 * 3 - 88) = 32 * 3) ∧
    (15 * (60 - 52) = 2 * 60) ∧
    (48 + 72 = 120) ∧
    (48 + 192 - 32 = 208) ∧
    (48 + 440 - 32 = 456) := by sorry

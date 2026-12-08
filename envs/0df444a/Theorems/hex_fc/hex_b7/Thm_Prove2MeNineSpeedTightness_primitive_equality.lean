-- Prove2me | Theorems.hex_fc.hex_b7.Thm_Prove2MeNineSpeedTightness_primitive_equality
-- name    : Prove2MeNineSpeedTightness.primitive_equality
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T03:56:18.432204+00:00
-- url     : https://prove2.me/theorems/fcb7408a-814e-5b7d-962f-d5f2b38251b1
-- title:
--   Unrestricted primitive classification at one tenth
-- statement:
--   For every increasing tuple of nine positive speeds with gcd one, loneliness is at most 1/10 exactly when the tuple is 1 through 9. That tuple has loneliness exactly 1/10. [Original source](https://zenodo.org/records/8275490) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/tight-nine-speeds/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/tight-nine-speeds/README.md)
-- source:
--   Goddyn and Wong, Tight Instances of the Lonely Runner, ten-runner census and unrestricted equality question, https://zenodo.org/records/8275490

import Definitions.hex_8d.hex_4e.Def_Prove2MeNineSpeedTightness

open Prove2MeNineSpeedTightness

open scoped BigOperators

theorem Prove2MeNineSpeedTightness.primitive_equality (v : Fin 9 → ℕ) (hv : Speeds v) (hp : Primitive v) :
    (loneliness v ≤ 1/10 ↔ Consecutive v) ∧ (Consecutive v → loneliness v=1/10) := by sorry

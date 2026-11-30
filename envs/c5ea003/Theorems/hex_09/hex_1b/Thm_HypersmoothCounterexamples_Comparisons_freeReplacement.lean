-- Prove2me | Theorems.hex_09.hex_1b.Thm_HypersmoothCounterexamples_Comparisons_freeReplacement
-- name    : HypersmoothCounterexamples.Comparisons.freeReplacement
-- status  : Proved
-- author  : @username
-- created : 2026-11-27T15:04:02.282185+00:00
-- url     : https://prove2.me/theorems/091bfd9a-4416-538e-abd4-d3548ec7deef
-- title:
--   Lemma 7.2 — Free replacement and the dimension bound for nonfree arrays
-- statement:
--   The free part consists of arrays whose distinct forward translates never coincide. Here $C_d$ is the full Cantor-alphabet shift and $E_D^A$ is the shift over a standard Borel alphabet $A$.
--
--   For $d\ge1$, $C_d$ reduces to its free part.
--   The nonfree part of $E_D^A$ reduces to $C_{D-1}$ for $D\ge2$.
-- source:
--   Two commuting maps and the failure of hypersmoothness for binary quadrant shifts, comparison manuscript, Lemma 7.2 (lem:free-replacement), TeX line 942

import Definitions.hex_4c.hex_b3.Def_QuadrantResidual20261127
set_option autoImplicit false
open HypersmoothCounterexamples
open HypersmoothCounterexamples.Comparisons
open Filter

theorem HypersmoothCounterexamples.Comparisons.freeReplacement
    (A : Type*) [MeasurableSpace A] [StandardBorelSpace A] :
    (∀ d : ℕ, 1 ≤ d → BorelReducible (ShiftRel d Cantor) (FreeShiftRel d Cantor)) ∧
    (∀ D : ℕ, 2 ≤ D → BorelReducible (NonfreeRel D A) (ShiftRel (D - 1) Cantor)) := by sorry

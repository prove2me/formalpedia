-- Prove2me | Theorems.hex_e8.hex_95.Thm_UnitaryProducts_Prose_sharp_unit_step_expanded
-- name    : UnitaryProducts.Prose.sharp_unit_step_expanded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:24:57.019446+00:00
-- url     : https://prove2.me/theorems/e8951303-e8c0-5a84-8bf4-8cc67031491e
-- title:
--   Prose: sharp unit step expanded
-- statement:
--   The expanded phase in the proof of Example 4.4.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/SharpnessExpansion.lean#L31-L44
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/SharpnessExpansion.lean#L31-L44

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Complex Real Set Matrix MeasureTheory
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.Prose

theorem UnitaryProducts.Prose.sharp_unit_step_expanded {T : ℕ} (hT : 0 < T)
    {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsEvolution (fun t ↦ sharpFamily (t / T)) U 0 T) :
    (unitProduct sharpFamily T).1 =
      evol (Matrix.diagonal ![(1 : ℂ), -1])
        ((T : ℝ) / 3 - 1 / 2 + 1 / (6 * T)) := by sorry

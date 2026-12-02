-- Prove2me | Theorems.hex_e4.hex_d2.Thm_UnitaryProducts_Prose_subdivided_evolution
-- name    : UnitaryProducts.Prose.subdivided_evolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:35:20.338556+00:00
-- url     : https://prove2.me/theorems/e4d2d055-0a88-525d-815d-6138f03fce18
-- title:
--   Prose: subdivided evolution
-- statement:
--   Section 5: dividing the Hamiltonian by a positive integer and multiplying
--   its duration by that integer preserves the evolution after the corresponding
--   change of time, including its final value.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Discussion.lean#L118-L132
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Discussion.lean#L118-L132

module
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_38.hex_a0.Def_UnitaryProducts_Prose_Discussion
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Prose
open UnitaryProducts.Paper

theorem UnitaryProducts.Prose.subdivided_evolution {d : ℕ}
    {H U : ℝ → Matrix (Fin d) (Fin d) ℂ} {T : ℝ}
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    {n : ℕ} (hn : 0 < n) :
    IsEvolution (fun t ↦ (n : ℝ)⁻¹ • H (t / ((n : ℝ) * T)))
      (fun t ↦ U (t / n)) 0 ((n : ℝ) * T) ∧
      U (((n : ℝ) * T) / n) = U T := by sorry

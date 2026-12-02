-- Prove2me | Theorems.hex_f9.hex_42.Thm_UnitaryProducts_Prose_regulated_family_with_jump
-- name    : UnitaryProducts.Prose.regulated_family_with_jump
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:33:48.961001+00:00
-- url     : https://prove2.me/theorems/f942a5b2-e8a4-5668-a95f-94a545323228
-- title:
--   Prose: regulated family with jump
-- statement:
--   Section 2: a regulated Hermitian family can have an actual jump.
--   The two one-sided limits at `1/2` are the distinct matrices `0` and `1`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Fidelity.lean#L188-L219
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Fidelity.lean#L188-L219

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_1b.hex_ba.Def_UnitaryProducts_Prose_ExactCorrection
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
public import Definitions.hex_01.hex_cb.Def_UnitaryProducts_Prose_Fidelity
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.regulated_family_with_jump [NeZero d] :
    ∃ H : ℝ → 𝕄, IsRegulated H 0 1 ∧
      (∀ t, (H t).IsHermitian) ∧
      Tendsto H (𝓝[<] (1 / 2 : ℝ)) (𝓝 0) ∧
      Tendsto H (𝓝[>] (1 / 2 : ℝ)) (𝓝 1) ∧ (0 : 𝕄) ≠ 1 := by sorry

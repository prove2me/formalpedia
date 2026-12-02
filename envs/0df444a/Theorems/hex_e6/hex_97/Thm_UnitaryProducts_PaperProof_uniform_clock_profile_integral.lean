-- Prove2me | Theorems.hex_e6.hex_97.Thm_UnitaryProducts_PaperProof_uniform_clock_profile_integral
-- name    : UnitaryProducts.PaperProof.uniform_clock_profile_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:34.206162+00:00
-- url     : https://prove2.me/theorems/e697a54e-118f-5244-b9f2-a1a175038848
-- title:
--   Paper Proof: uniform clock profile integral
-- statement:
--   Normalize Theorem 4.2's explicit two-half-cell and `N-1`-full-cell split.
--   Adding the two endpoint integrals gives exactly one full centered cell.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L513-L527
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L513-L527

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_83.hex_cd.Def_UnitaryProducts_PaperProof_UniformCellGeometry
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
public import Definitions.hex_ba.hex_0f.Def_UnitaryProducts_Prose_ResidualPointwise
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_03.hex_1d.Def_UnitaryProducts_PaperProof_UniformCells
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
attribute [local instance] UnitaryProducts.PaperProof.uniformMeasurableSpace
attribute [local instance] UnitaryProducts.PaperProof.uniformBorelSpace

theorem UnitaryProducts.PaperProof.uniform_clock_profile_integral {N : ℕ} (hN : 0 < N) {f : ℝ → ℝ}
    (hf : Continuous f) :
    IntervalIntegrable (fun s ↦ f ((N : ℝ) * s - clock (N * s))) volume 0 1 ∧
    (∫ s in (0 : ℝ)..1, f ((N : ℝ) * s - clock (N * s))) =
      ∫ u in (-(1/2) : ℝ)..(1/2), f u := by sorry

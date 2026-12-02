-- Prove2me | Theorems.hex_eb.hex_17.Thm_UnitaryProducts_PaperProof_unified_mesh_norm_eq_integrals
-- name    : UnitaryProducts.PaperProof.unified_mesh_norm_eq_integrals
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:08:52.868168+00:00
-- url     : https://prove2.me/theorems/eb17769d-2bd2-5e56-973f-2b9c58d5f345
-- title:
--   Paper Proof: unified mesh norm eq integrals
-- statement:
--   the C² jump bound in Theorem 4.6: the sum of increment norms is exactly the sum of norms
--   of the derivative integrals on the adjacent sampling intervals.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/TightFTC.lean#L74-L86
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/TightFTC.lean#L74-L86

module
public import Mathlib
public import Definitions.hex_95.hex_20.Def_UnitaryProducts_PaperProof_TightFTC
set_option autoImplicit true
@[expose] public section
public section
open Set MeasureTheory Real
open scoped Topology BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "J" => Icc (0 : ℝ) 1

theorem UnitaryProducts.PaperProof.unified_mesh_norm_eq_integrals {F : ℝ → E}
    (hF : ContDiffOn ℝ 1 F J) {T : ℕ} (hT : 0 < T) :
    (∑ j ∈ Finset.range T, ‖F (((j : ℝ) + 1) / T) - F (j / T)‖) =
      ∑ j ∈ Finset.range T,
        ‖∫ s in (j : ℝ) / T..((j : ℝ) + 1) / T, derivWithin F J s‖ := by sorry

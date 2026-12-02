-- Prove2me | Theorems.hex_e8.hex_29.Thm_UnitaryProducts_Prose_exists_unitProduct_of_unitaries
-- name    : UnitaryProducts.Prose.exists_unitProduct_of_unitaries
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:34:41.093181+00:00
-- url     : https://prove2.me/theorems/e829b394-e2e2-50cd-bb2e-0ed2f35750b4
-- title:
--   Prose: exists unit Product of unitaries
-- statement:
--   Every finite product of unitaries is the T-step product of a Hermitian
--   family: choose logarithms of the factors and extend their sample values.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitaryFactors.lean#L27-L42
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitaryFactors.lean#L27-L42

module
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
public import Definitions.hex_76.hex_94.Def_UnitaryProducts_Prose_UnitaryFactors
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open UnitaryProducts.Paper UnitaryProducts.PaperProof
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Prose

theorem UnitaryProducts.Prose.exists_unitProduct_of_unitaries {d T : ℕ} (hT : 0 < T)
    (U : ℕ → Matrix (Fin d) (Fin d) ℂ) (hU : ∀ j < T, star (U j) * U j = 1) :
    ∃ H : ℝ → Matrix (Fin d) (Fin d) ℂ,
      (∀ s, (H s).IsHermitian) ∧
      (∀ j < T, evol (H (j / T)) 1 = U j) ∧
      (unitProduct H T).1 = ((List.range T).map U).reverse.prod := by sorry

-- Prove2me | Theorems.hex_e2.hex_e5.Thm_UnitaryProducts_PaperProof_walk_leading_equivalents
-- name    : UnitaryProducts.PaperProof.walk_leading_equivalents
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:25:11.169164+00:00
-- url     : https://prove2.me/theorems/e2e51463-319a-5133-beba-b8875ddd4a53
-- title:
--   Paper Proof: walk leading equivalents
-- statement:
--   Both asymptotic equivalences in the final display of Appendix B.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkCoefficients.lean#L178-L190
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkCoefficients.lean#L178-L190

module
public import Definitions.hex_61.hex_23.Def_UnitaryProducts_PaperProof_ScalarGapLimits
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_6a.hex_01.Def_UnitaryProducts_PaperProof_WalkCoefficients
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open scoped Topology
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.walk_leading_equivalents :
    Asymptotics.IsEquivalent (𝓝[>] 0) (fun θ ↦ walk_square (2 * π - θ))
      (fun θ ↦ walk_leading (2 * π - θ)) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0) (fun θ ↦ walk_leading (2 * π - θ))
      (fun θ ↦ (8 / π + 5 * π / 2 + 2) / θ ^ 3) := by sorry

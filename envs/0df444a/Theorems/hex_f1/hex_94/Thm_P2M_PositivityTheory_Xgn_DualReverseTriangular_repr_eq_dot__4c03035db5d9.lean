-- Prove2me | Theorems.hex_f1.hex_94.Thm_P2M_PositivityTheory_Xgn_DualReverseTriangular_repr_eq_dot__4c03035db5d9
-- name    : P2M_PositivityTheory_Xgn_DualReverseTriangular_repr_eq_dot__4c03035db5d9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:00:30.353602+00:00
-- url     : https://prove2.me/theorems/f1941cc3-ec35-52c4-a9ec-47fca63d026d
-- title:
--   P2 M Positivity Theory Xgn Dual Reverse Triangular repr eq dot  4c03035db5d9: P2 M Positivity Theory Xgn Dual Reverse Triangular repr eq dot  4c03035db5d9
-- statement:
--   The P2 M Positivity Theory Xgn Dual Reverse Triangular repr eq dot  4c03035db5d9 construction uses the P2 M Positivity Theory Xgn Dual Reverse Triangular repr eq dot  4c03035db5d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/DualBasisReverseTriangular.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/DualBasisReverseTriangular.lean#L19-L25

import Mathlib
import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_4d.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_BundleObjects
import Definitions.hex_25.hex_1b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_DualBasisReverseTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GlobalTheory.CompanionTheory.Ar.Num (dotDual)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.DualReverseTriangular

theorem P2M_PositivityTheory_Xgn_DualReverseTriangular_repr_eq_dot__4c03035db5d9 {Ω : Type} [Field Ω] {r : ℕ} (w v : Module.Basis (Fin r) Ω (Fin r → Ω))
    (h : ∀ i j, w i ⬝ᵥ v j = if i = j.rev then 1 else 0) (z : Fin r → Ω) (j : Fin r) :
    w.repr z j.rev = z ⬝ᵥ v j := by sorry

alias «PositivityTheory».«Xgn».«DualReverseTriangular».«repr_eq_dot'» := P2M_PositivityTheory_Xgn_DualReverseTriangular_repr_eq_dot__4c03035db5d9

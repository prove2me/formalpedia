-- Prove2me | Theorems.hex_f1.hex_ff.Thm_GlobalTheory_BaseVacuum_ProductTheta_fixed_prod
-- name    : GlobalTheory.BaseVacuum.ProductTheta.fixed_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:55:42.518809+00:00
-- url     : https://prove2.me/theorems/f1ffc010-0007-5d19-a717-1319ea171cde
-- title:
--   Product Theta: fixed prod
-- statement:
--   The Product Theta construction uses the fixed prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeIntertwinerProdOrthogonalBlocks.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeIntertwinerProdOrthogonalBlocks.lean#L61-L68

import Mathlib
import Definitions.hex_42.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkLat
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_bd.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerProdOrthogonalBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.BaseVacuum
open Classical
open scoped BigOperators
open GlobalTheory GlobalTheory.BaseVacuum GlobalTheory.BaseVacuum.ProductTheta
variable (L : PeriodPair) {ι m : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]

theorem GlobalTheory.BaseVacuum.ProductTheta.fixed_prod (ω₀ : ℂ) (c' : ℝ)
    (hF : F0 L ω₀ m ∈ fixedBy (stdH L m) (alphaQ c' (stdH L m)) (stdLat L m)) :
    F0 L ω₀ (ι × m) ∈ fixedBy (stdH L (ι × m)) (alphaQ c' (stdH L (ι × m))) (stdLat L (ι × m)) := by sorry

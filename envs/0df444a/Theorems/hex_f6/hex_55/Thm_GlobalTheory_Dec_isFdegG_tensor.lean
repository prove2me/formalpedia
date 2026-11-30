-- Prove2me | Theorems.hex_f6.hex_55.Thm_GlobalTheory_Dec_isFdegG_tensor
-- name    : GlobalTheory.Dec.isFdegG_tensor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:43:49.863127+00:00
-- url     : https://prove2.me/theorems/f6550b3f-2cf5-5c1e-b0cb-b47e90f4e7f0
-- title:
--   Dec: is Fdeg G tensor
-- statement:
--   The Dec construction uses the is Fdeg G tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CompletedTensorDiscreteSeriesIrreducibleFormalDe.lean#L14-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CompletedTensorDiscreteSeriesIrreducibleFormalDe.lean#L14-L36

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_35.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsURepTensor
import Definitions.hex_25.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFdegGOfTotal
import Definitions.hex_02.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsIrrAndDenseOfIsFdegG
import Definitions.hex_7e.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CompletedTensorDiscreteSeriesIrreducibleFormalDe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
open GlobalTheory GlobalTheory.Dec

theorem GlobalTheory.Dec.isFdegG_tensor (B : RowsAut) (d : InfinitePlace B.I.F → ℝ)
    (hU : ∀ v, IsURepOn (UJset (B.I.ε v)) (B.σ v)) (hF : ∀ v, IsFdeg (muG (B.I.ε v)) (B.σ v) (d v)) :
    IsFdegG (muInf B.I) B.σs (∏ v, d v) := by sorry

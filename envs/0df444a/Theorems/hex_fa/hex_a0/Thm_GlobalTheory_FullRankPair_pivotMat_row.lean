-- Prove2me | Theorems.hex_fa.hex_a0.Thm_GlobalTheory_FullRankPair_pivotMat_row
-- name    : GlobalTheory.FullRankPair.pivotMat_row
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:35:29.681751+00:00
-- url     : https://prove2.me/theorems/faa0f862-d6f6-5454-8684-c037d687f8ca
-- title:
--   Full Rank Pair: pivot Mat row
-- statement:
--   The Full Rank Pair construction uses the pivot Mat row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankNormalFormValuation.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankNormalFormValuation.lean#L67-L71

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_31.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankNormalFormValuation
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.FullRankPair
variable {k : Type} [Field k]

theorem GlobalTheory.FullRankPair.pivotMat_row {m : ℕ} (x ψ : Fin m → k) (i : Fin m) (hx : x i ≠ 0) (j : Fin m) :
    pivotMat x ψ i i j = ψ j := by sorry

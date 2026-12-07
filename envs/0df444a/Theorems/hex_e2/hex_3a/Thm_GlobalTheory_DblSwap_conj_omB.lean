-- Prove2me | Theorems.hex_e2.hex_3a.Thm_GlobalTheory_DblSwap_conj_omB
-- name    : GlobalTheory.DblSwap.conj_omB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:52:19.407526+00:00
-- url     : https://prove2.me/theorems/e23a1296-b516-5774-8043-1cdedc51898c
-- title:
--   Dbl Swap: conj om B
-- statement:
--   The Dbl Swap construction uses the conj om B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleLocalGlEmbeddingTheta.lean#L146-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleLocalGlEmbeddingTheta.lean#L146-L155

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_c4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryElementActsLocalOperatorAtPlaceStatement
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroComplementaryAdelicSchwartzFunction
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_99.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdempotentConjugationSignStatement
import Definitions.hex_28.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeylElementDoubledStatement
import Definitions.hex_08.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearModelLocalGoodPlaceStatement
import Definitions.hex_f3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalGlEmbeddingTheta
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.DblSwap
open GlobalTheory.SplitWeil GlobalTheory.SplitFlip

theorem GlobalTheory.DblSwap.conj_omB {F : Type} [Field F] [NumberField F] {v : Pl F} {A' D : Type} [Fintype A'] [DecidableEq A'] [Fintype D]
    [DecidableEq D] (ν α : (Fv F v)ˣ →* ℂˣ) (g : GL A' (Fv F v)) (Ψ : Matrix A' D (Fv F v) → ℂ) (Y : Matrix A' D (Fv F v)) :
    starRingEnd ℂ (omB ν α g 1 Ψ Y) =
      (starRingEnd ℂ (ν (gdet g) : ℂ) / (ν (gdet g) : ℂ)) * omB ν α g 1 (fun Z => starRingEnd ℂ (Ψ Z)) Y := by sorry

-- Prove2me | Theorems.hex_ec.hex_f1.Thm_GlobalTheory_SphTheta_IntTranslate_leftSum_eq_swap
-- name    : GlobalTheory.SphTheta.IntTranslate.leftSum_eq_swap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:02:11.500724+00:00
-- url     : https://prove2.me/theorems/ecf1246d-e71e-5484-a90b-98682538a7aa
-- title:
--   Int Translate: left Sum eq swap
-- statement:
--   The Int Translate construction uses the left Sum eq swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumDiagOrderEqOfIntegralTranslateIndicatorRelati.lean#L271-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumDiagOrderEqOfIntegralTranslateIndicatorRelati.lean#L271-L302

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_29.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSymmetricElementaryDivisorsUnitary
import Definitions.hex_f2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumDiagOrderEqOfIntegralTranslateIndicatorRelati
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
open GlobalTheory GlobalTheory.SphTheta GlobalTheory.SphTheta.IntTranslate
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {m : ℕ}

theorem GlobalTheory.SphTheta.IntTranslate.leftSum_eq_swap {ϖ : L} {σ : L →+* L} {q : ℕ} (hU : IsUnramInv ϖ σ q) {ι κ : Type} [Fintype ι] [Fintype κ]
    (c : ι → ℂ) (c' : κ → ℂ) (U : ι → GL (Fin m) L) (V : κ → GL (Fin m) L)
    (H : ∀ t : GL (Fin m) L, leftSum c U t = rightSum c' V t) (t : GL (Fin m) L) :
    leftSum c U t = leftSum c' (fun j => antiG L m * glT (V j) * antiG L m) t := by sorry

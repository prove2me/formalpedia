-- Prove2me | Theorems.hex_fe.hex_03.Thm_GlobalTheory_T_local_weil_operator_continuous
-- name    : GlobalTheory.T.local_weil_operator_continuous
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:21:37.040555+00:00
-- url     : https://prove2.me/theorems/fe03c799-c0d9-52ae-adf8-7a13b966f6ff
-- title:
--   T: local weil operator continuous
-- statement:
--   The T construction uses the local weil operator continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalWeilOperatorContinuousStatement.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalWeilOperatorContinuousStatement.lean#L11-L14

import Mathlib
import Definitions.hex_0f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorContinuous
import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_92.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorContinuousStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_weil_operator_continuous : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ f : SInf F (Fin a' × Fin (a + a')), ContinuousOn (fun g => locOpInf (om' (g, 1)) f) (UAt σ G.V' (evI F)) := by sorry

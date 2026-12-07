-- Prove2me | Theorems.hex_e1.hex_a2.Thm_GlobalTheory_StdPairMatch_bigF_stdA_of_det_eq_zero
-- name    : GlobalTheory.StdPairMatch.bigF_stdA_of_det_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:05:32.345418+00:00
-- url     : https://prove2.me/theorems/e1a2a4f8-5158-5df9-9678-a7ba5e414c50
-- title:
--   Std Pair Match: big F std A of det eq zero
-- statement:
--   The Std Pair Match construction uses the big F std A of det eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardPairLocalZetaMatchNeZero.lean#L210-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardPairLocalZetaMatchNeZero.lean#L210-L216

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_be.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFrameDatumZetaIntegralEqSmaller
import Definitions.hex_0b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairLocalZetaMatchNeZero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.StdPairMatch
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil Matrix MeasureTheory
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k]

theorem GlobalTheory.StdPairMatch.bigF_stdA_of_det_eq_zero (ν : kˣ →* ℂˣ) (ϖ : kˣ) (c : ℕ) {a a' : ℕ} {X : Matrix (Fin a) (Fin (a + a')) k}
    (hX : (blk₁ X).det = 0) : bigF (haarVol (KO k (Fin a))) ϖ ν (stdA ν ϖ c a a') X = 0 := by sorry

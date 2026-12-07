-- Prove2me | Theorems.hex_dd.hex_23.Thm_P2M_GlobalTheory_LeviModulus_HCoord_cA_incV__ae4639431dfe
-- name    : P2M_GlobalTheory_LeviModulus_HCoord_cA_incV__ae4639431dfe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:17:44.577947+00:00
-- url     : https://prove2.me/theorems/dd23fdfa-8753-5e02-8cb2-a0c82ddb1893
-- title:
--   P2 M Global Theory Levi Modulus HCoord c A inc V  ae4639431dfe: P2 M Global Theory Levi Modulus HCoord c A inc V  ae4639431dfe
-- statement:
--   The P2 M Global Theory Levi Modulus HCoord c A inc V  ae4639431dfe construction uses the P2 M Global Theory Levi Modulus HCoord c A inc V  ae4639431dfe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IncMMulVecIncV.lean#L153-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IncMMulVecIncV.lean#L153-L155

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCA
import Definitions.hex_13.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatMulVec
import Definitions.hex_73.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMMulVecIncV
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LeviModulus GlobalTheory.UnipMass
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviModulus GlobalTheory.LeviModulus.HCoord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_LeviModulus_HCoord_cA_incV__ae4639431dfe (σ : E →ₐ[F] E) {n : ℕ} (x : Fin n → E) :
    (fun i => cA σ (incV F x i)) = incV F (fun i => σ (x i)) := by sorry

alias «GlobalTheory».«LeviModulus».«HCoord».«cA_incV'» := P2M_GlobalTheory_LeviModulus_HCoord_cA_incV__ae4639431dfe

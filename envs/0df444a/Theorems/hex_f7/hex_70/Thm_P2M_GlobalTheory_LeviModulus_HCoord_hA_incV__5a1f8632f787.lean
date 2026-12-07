-- Prove2me | Theorems.hex_f7.hex_70.Thm_P2M_GlobalTheory_LeviModulus_HCoord_hA_incV__5a1f8632f787
-- name    : P2M_GlobalTheory_LeviModulus_HCoord_hA_incV__5a1f8632f787
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:34:11.791911+00:00
-- url     : https://prove2.me/theorems/f770fe17-2f0e-5f6a-b5e2-2b9446fff729
-- title:
--   P2 M Global Theory Levi Modulus HCoord h A inc V  5a1f8632f787: P2 M Global Theory Levi Modulus HCoord h A inc V  5a1f8632f787
-- statement:
--   The P2 M Global Theory Levi Modulus HCoord h A inc V  5a1f8632f787 construction uses the P2 M Global Theory Levi Modulus HCoord h A inc V  5a1f8632f787 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IncMMulVecIncV.lean#L157-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IncMMulVecIncV.lean#L157-L160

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

theorem P2M_GlobalTheory_LeviModulus_HCoord_hA_incV__5a1f8632f787 (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (a b : Fin n → E) :
    hA σ J (incV F a) (incV F b) = inclR (F := F) (AF F) (form σ J a b) := by sorry

alias «GlobalTheory».«LeviModulus».«HCoord».«hA_incV'» := P2M_GlobalTheory_LeviModulus_HCoord_hA_incV__5a1f8632f787

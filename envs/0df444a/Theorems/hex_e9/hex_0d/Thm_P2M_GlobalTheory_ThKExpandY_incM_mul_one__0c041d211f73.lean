-- Prove2me | Theorems.hex_e9.hex_0d.Thm_P2M_GlobalTheory_ThKExpandY_incM_mul_one__0c041d211f73
-- name    : P2M_GlobalTheory_ThKExpandY_incM_mul_one__0c041d211f73
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T17:08:37.480959+00:00
-- url     : https://prove2.me/theorems/e90de65b-2465-54aa-951a-a2f3ddc782a2
-- title:
--   P2 M Global Theory Th KExpand Y inc M mul one  0c041d211f73: P2 M Global Theory Th KExpand Y inc M mul one  0c041d211f73
-- statement:
--   The P2 M Global Theory Th KExpand Y inc M mul one  0c041d211f73 construction uses the P2 M Global Theory Th KExpand Y inc M mul one  0c041d211f73 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDimension.lean#L103-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDimension.lean#L103-L110

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_62.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapAdaptedPlaneContinuous
import Definitions.hex_27.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveHomogeneousFunctionalLinearStatement
import Definitions.hex_b8.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlanePairDecompositionStatement
import Definitions.hex_29.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairPlaneIntertwiningIntegralStatement
import Definitions.hex_a9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairPlaneLocalFunctionalIdentityStatement
import Definitions.hex_03.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDimension
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ThKExpandY

theorem P2M_GlobalTheory_ThKExpandY_incM_mul_one__0c041d211f73 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {n n₁ d : ℕ} (ι : Matrix (Fin n) (Fin n₁) E) (U : Matrix (Fin n₁) (Fin d) E) :
    incM F (ι * U) = incM F ι * incM F U * (incM F (1 : Matrix (Fin d) (Fin d) E))ᵀ := by sorry

alias «GlobalTheory».«ThKExpandY».«incM_mul_one'» := P2M_GlobalTheory_ThKExpandY_incM_mul_one__0c041d211f73

-- Prove2me | Theorems.hex_ee.hex_0f.Thm_GlobalTheory_ThK_EvTwoNe_ei_surjective
-- name    : GlobalTheory.ThK.EvTwoNe.ei_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:39:23.18241+00:00
-- url     : https://prove2.me/theorems/ee0ff4ba-2c5b-5132-9daa-b62f2515dccd
-- title:
--   Ev Two Ne: ei surjective
-- statement:
--   The Ev Two Ne construction uses the ei surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairDoubleDescentModels.lean#L30-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairDoubleDescentModels.lean#L30-L45

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_07.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneZeroInsertionLinearApply
import Definitions.hex_63.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneDarbouxCoordinatesExistStatement
import Definitions.hex_6f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneDarbouxCoordinatesCompatibleStatement
import Definitions.hex_cd.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicEvaluationPreservesSchwartzStatement
import Definitions.hex_5d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEvaluationSchwartzBruhatImageStatement
import Definitions.hex_55.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenIntertwinerModelsStatement
import Definitions.hex_6d.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerArchimedeanStatement
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_e1.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerExtension
import Definitions.hex_10.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductSchwartzGlue
import Definitions.hex_07.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDoubleDescentModels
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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvTwoNe
open GlobalTheory.ThK.PlaneEv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.EvTwoNe.ei_surjective {n d d₁ : ℕ} (hd : d = d₁ + 2) : Function.Surjective (ei (n := n) F hd) := by sorry

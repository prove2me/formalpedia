-- Prove2me | Theorems.hex_f5.hex_06.Thm_GlobalTheory_ImaginaryModulus_splitIm_apply
-- name    : GlobalTheory.ImaginaryModulus.splitIm_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:40:07.648911+00:00
-- url     : https://prove2.me/theorems/f506acf3-225e-554d-935e-e981e0143baa
-- title:
--   Imaginary Modulus: split Im apply
-- statement:
--   The Imaginary Modulus construction uses the split Im apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarCharMulConjEqAbs.lean#L96-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarCharMulConjEqAbs.lean#L96-L97

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCA
import Definitions.hex_b2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharProdCongr
import Definitions.hex_fb.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRestrictScalarsMatrixLeftRightMulAdeleTens
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddHaarLeftRightMulAdelicMatricesModule
import Definitions.hex_bf.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarCharMulConjEqAbs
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LeviModulus
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ImaginaryModulus
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) [IsTopologicalRing (AE F E)]

theorem GlobalTheory.ImaginaryModulus.splitIm_apply (hσ : ∀ x, σ (σ x) = x) (δ : E) (hδ0 : δ ≠ 0) (hδ : σ δ = -δ) (p : imA σ × imA σ) :
    splitIm σ hσ δ hδ0 hδ p = (p.1 : AE F E) + inclR (F := F) (AF F) δ * p.2 := by sorry

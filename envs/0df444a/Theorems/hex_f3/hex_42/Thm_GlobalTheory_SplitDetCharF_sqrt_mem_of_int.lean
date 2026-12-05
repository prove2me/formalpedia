-- Prove2me | Theorems.hex_f3.hex_42.Thm_GlobalTheory_SplitDetCharF_sqrt_mem_of_int
-- name    : GlobalTheory.SplitDetCharF.sqrt_mem_of_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:14:10.619746+00:00
-- url     : https://prove2.me/theorems/f342eb48-c452-5242-87eb-631046ac7664
-- title:
--   Split Det Char F: sqrt mem of int
-- statement:
--   The Split Det Char F construction uses the sqrt mem of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHalfAbstract.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHalfAbstract.lean#L17-L26

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_73.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebra
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.SplitDetCharF
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.SplitDetCharF.sqrt_mem_of_int (d : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (y : Fv F v)
    (hy : y * y = algebraMap F (Fv F v) (d : F)) : y ∈ v.adicCompletionIntegers F := by sorry

-- Prove2me | Theorems.hex_fd.hex_a4.Thm_GlobalTheory_UnrTate_exists_mul_mem_of_count
-- name    : GlobalTheory.UnrTate.exists_mul_mem_of_count
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:00:05.487047+00:00
-- url     : https://prove2.me/theorems/fda430e0-f71f-5b68-b0e4-35346b179b76
-- title:
--   Unr Tate: exists mul mem of count
-- statement:
--   The Unr Tate construction uses the exists mul mem of count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLocalIdealOfCountLeOrder.lean#L43-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLocalIdealOfCountLeOrder.lean#L43-L108

import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_aa.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalIdealOfCountLeOrder
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open GlobalTheory GlobalTheory.UnrTate
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.UnrTate.exists_mul_mem_of_count {v : HeightOneSpectrum (𝓞 F)} {𝔞 : FractionalIdeal (𝓞 E)⁰ E} (h𝔞 : 𝔞 ≠ 0)
    {z : E} (hz : z ≠ 0)
    (h : ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v →
      FractionalIdeal.count E w 𝔞 ≤ -WithZero.log (w.valuation E z)) :
    ∃ s : 𝓞 F, s ∉ v.asIdeal ∧ algebraMap F E (s : F) * z ∈ 𝔞 := by sorry

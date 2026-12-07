-- Prove2me | Theorems.hex_de.hex_e3.Thm_GlobalTheory_UnrTate_count_spanSingleton_eq
-- name    : GlobalTheory.UnrTate.count_spanSingleton_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:59:16.978821+00:00
-- url     : https://prove2.me/theorems/dee3f1e3-448c-5eb1-ac44-ffc05a5792d6
-- title:
--   Unr Tate: count span Singleton eq
-- statement:
--   The Unr Tate construction uses the count span Singleton eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIdealCountLeOrder.lean#L15-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIdealCountLeOrder.lean#L15-L41

import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_e3.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdealCountLeOrder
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

theorem GlobalTheory.UnrTate.count_spanSingleton_eq (w : HeightOneSpectrum (𝓞 E)) {x : E} (hx : x ≠ 0) :
    FractionalIdeal.count E w (FractionalIdeal.spanSingleton (𝓞 E)⁰ x) = -WithZero.log (w.valuation E x) := by sorry

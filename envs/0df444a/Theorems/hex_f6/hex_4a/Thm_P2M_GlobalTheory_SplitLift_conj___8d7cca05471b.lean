-- Prove2me | Theorems.hex_f6.hex_4a.Thm_P2M_GlobalTheory_SplitLift_conj___8d7cca05471b
-- name    : P2M_GlobalTheory_SplitLift_conj___8d7cca05471b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:21:02.583859+00:00
-- url     : https://prove2.me/theorems/f64a3fbd-d4f8-5125-a81b-383a869e4b0f
-- title:
--   P2 M Global Theory Split Lift conj   8d7cca05471b: P2 M Global Theory Split Lift conj   8d7cca05471b
-- statement:
--   The P2 M Global Theory Split Lift conj   8d7cca05471b construction uses the P2 M Global Theory Split Lift conj   8d7cca05471b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq.lean#L234-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq.lean#L234-L240

import Mathlib
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.Aut IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitLift
open GlobalTheory.InertUmax
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L

theorem P2M_GlobalTheory_SplitLift_conj___8d7cca05471b (s : SplitPlace L) (δ : L) (d : L⁺) (hd : δ * δ = algebraMap L⁺ L d) (hr : s.i δ ≠ 0)
    (hδ : IsCMField.complexConj L δ = -δ)
    (q : s.v.adicCompletion L⁺ × s.v.adicCompletion L⁺ × AL L) :
    conjAL L (θ s δ d hd hr q) = θ s δ d hd hr (q.2.1, q.1, conjAL L q.2.2) := by sorry

alias «GlobalTheory».«SplitLift».«conj_θ» := P2M_GlobalTheory_SplitLift_conj___8d7cca05471b

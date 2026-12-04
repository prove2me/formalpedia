-- Prove2me | Theorems.hex_f4.hex_83.Thm_P2M_GlobalTheory_SplitLift_compAt___e6f925388c3c
-- name    : P2M_GlobalTheory_SplitLift_compAt___e6f925388c3c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:21:05.685365+00:00
-- url     : https://prove2.me/theorems/f4836418-3465-588e-a7aa-6a771bb87b41
-- title:
--   P2 M Global Theory Split Lift comp At   e6f925388c3c: P2 M Global Theory Split Lift comp At   e6f925388c3c
-- statement:
--   The P2 M Global Theory Split Lift comp At   e6f925388c3c construction uses the P2 M Global Theory Split Lift comp At   e6f925388c3c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq.lean#L226-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq.lean#L226-L232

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

theorem P2M_GlobalTheory_SplitLift_compAt___e6f925388c3c (s : SplitPlace L) (δ : L) (d : L⁺) (hd : δ * δ = algebraMap L⁺ L d) (hr : s.i δ ≠ 0)
    (q : s.v.adicCompletion L⁺ × s.v.adicCompletion L⁺ × AL L) {w : HeightOneSpectrum (𝓞 L⁺)}
    (hw : w ≠ s.v) : compAt L w (θ s δ d hd hr q) = compAt L w q.2.2 := by sorry

alias «GlobalTheory».«SplitLift».«compAt_θ» := P2M_GlobalTheory_SplitLift_compAt___e6f925388c3c

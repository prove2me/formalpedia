-- Prove2me | Theorems.hex_ee.hex_0b.Thm_GlobalTheory_SplitLift_compAt_Em
-- name    : GlobalTheory.SplitLift.compAt_Em
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:20:32.579669+00:00
-- url     : https://prove2.me/theorems/ee0b267f-4c95-5ace-ac5d-adaf84c3718d
-- title:
--   Split Lift: comp At Em
-- statement:
--   The Split Lift construction uses the comp At Em property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq.lean#L175-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq.lean#L175-L177

import Mathlib
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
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

theorem GlobalTheory.SplitLift.compAt_Em (s : SplitPlace L) (δ : L) {w : HeightOneSpectrum (𝓞 L⁺)} (hw : w ≠ s.v) :
    compAt L w (Em s δ) = 0 := by sorry

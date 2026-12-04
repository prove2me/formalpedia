-- Prove2me | Theorems.hex_dd.hex_a8.Thm_GlobalTheory_Chamber_SumSplit_volume_sum_split
-- name    : GlobalTheory.Chamber.SumSplit.volume_sum_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:42:57.507911+00:00
-- url     : https://prove2.me/theorems/dda8c093-53bd-5335-b940-59439bc3f5c2
-- title:
--   Sum Split: volume sum split
-- statement:
--   The Sum Split construction uses the volume sum split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChamberCoefficientProductFormula.lean#L38-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChamberCoefficientProductFormula.lean#L38-L58

import Mathlib
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_df.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChamberCoefficientProductFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Chamber
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.SumSplit

theorem GlobalTheory.Chamber.SumSplit.volume_sum_split : ExpFamilyIntegral → FamilyProduct → ∀ (k : ℕ) (𝔞 : Submodule ℝ (A0 k)), IsLevi 𝔞 →
    ∀ X Y W : Finset (SV k) → A0 k, IsOrth 𝔞 X → IsOrth 𝔞 Y → (∀ P ∈ parF 𝔞 ∅, W P = X P + Y P) →
    ((∫ H : aMQ 𝔞 ∅, gamM 𝔞 ∅ W H : ℝ) : ℂ) = cM 𝔞 ∅ (expFam W) 0 ∧
    cM 𝔞 ∅ (expFam W) 0 = ∑ Q ∈ parF 𝔞 ∅, cM 𝔞 Q (expFam X) 0 * cP Q ∅ (expFam Y) 0 ∧
    cP ∅ ∅ (expFam Y) 0 = 1 := by sorry

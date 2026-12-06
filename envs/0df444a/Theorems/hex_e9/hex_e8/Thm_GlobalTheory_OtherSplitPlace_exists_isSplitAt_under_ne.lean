-- Prove2me | Theorems.hex_e9.hex_e8.Thm_GlobalTheory_OtherSplitPlace_exists_isSplitAt_under_ne
-- name    : GlobalTheory.OtherSplitPlace.exists_isSplitAt_under_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:05:09.922098+00:00
-- url     : https://prove2.me/theorems/e9e88d2f-2a80-5032-94ab-a94b4140595a
-- title:
--   Other Split Place: exists is Split At under ne
-- statement:
--   The Other Split Place construction uses the exists is Split At under ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsOtherSplitPlaceWithDistinctRealPlace.lean#L11-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsOtherSplitPlaceWithDistinctRealPlace.lean#L11-L58

import Mathlib
import Definitions.hex_42.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOneOfMemLev
import Definitions.hex_b3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimeSplitCm
import Definitions.hex_d6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOtherSplitPlaceWithDistinctRealPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host
open GlobalTheory.HeckeUnrExt
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele (ideleMap ideleConj)
open GlobalTheory GlobalTheory.OtherSplitPlace

theorem GlobalTheory.OtherSplitPlace.exists_isSplitAt_under_ne : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E]
    (w₀ : HeightOneSpectrum (𝓞 E)), ∃ w₁ : HeightOneSpectrum (𝓞 E), GlobalTheory.UnitaryBC.IsSplitAt w₁ ∧
      w₁.under (𝓞 (maximalRealSubfield E)) ≠ w₀.under (𝓞 (maximalRealSubfield E)) := by sorry

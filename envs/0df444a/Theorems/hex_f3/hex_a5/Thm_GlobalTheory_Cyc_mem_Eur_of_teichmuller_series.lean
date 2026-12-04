-- Prove2me | Theorems.hex_f3.hex_a5.Thm_GlobalTheory_Cyc_mem_Eur_of_teichmuller_series
-- name    : GlobalTheory.Cyc.mem_Eur_of_teichmuller_series
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:09:23.252138+00:00
-- url     : https://prove2.me/theorems/f3a5b770-60ac-5d89-ae03-69d3964960eb
-- title:
--   Cyc: mem Eur of teichmuller series
-- statement:
--   The Cyc construction uses the mem Eur of teichmuller series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemEurOfTeichmullerSeries.lean#L475-L481
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemEurOfTeichmullerSeries.lean#L475-L481

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
open GlobalTheory GlobalTheory.Cyc
variable (l : ℕ) [Fact l.Prime]
open Series Completion
variable {l}
variable (io : PowerSeries ℤ_[l] →ₐ[ℤ_[l]] Ainf l)
variable {io}
variable (io)

theorem GlobalTheory.Cyc.mem_Eur_of_teichmuller_series (a : ℕ → Cb l) (ha : ∀ n, ∃ d, 0 < d ∧ a n ^ l ^ d = a n) (x : WCb l)
    (hx : ∀ k, (l : WCb l) ^ k ∣ x - ∑ n ∈ Finset.range k, (l : WCb l) ^ n * WittVector.teichmuller l (a n)) :
    x ∈ Eur io := by sorry

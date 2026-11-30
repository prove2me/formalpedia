-- Prove2me | Theorems.hex_ef.hex_91.Thm_GlobalTheory_SubringSeries_psubst_sub_mem
-- name    : GlobalTheory.SubringSeries.psubst_sub_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:58:01.8821+00:00
-- url     : https://prove2.me/theorems/ef91fb7e-9a74-4579-98a3-c1e68df836da
-- title:
--   Subring Series: psubst sub mem
-- statement:
--   The Subring Series construction uses the psubst sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L62-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L62-L72

import Mathlib
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_b9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubringSeries
open MvPowerSeries Formalism.FG.InjVAux
variable {K : Type} [Field K] {κ : Type}
variable {A : Subring K}

theorem GlobalTheory.SubringSeries.psubst_sub_mem {a b : MvPowerSeries κ K} (ha : PowerSeries.HasSubst a) (hb : PowerSeries.HasSubst b)
    (f : PowerSeries K) (c : K)
    (h : ∀ d : ℕ, C (c * PowerSeries.coeff d f) * (a ^ d - b ^ d) ∈ intS A κ) :
    C c * (f.subst a - f.subst b) ∈ intS A κ := by sorry

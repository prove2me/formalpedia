-- Prove2me | Theorems.hex_e5.hex_0c.Thm_GlobalTheory_SubringSeries_frob_subst
-- name    : GlobalTheory.SubringSeries.frob_subst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:55:26.108809+00:00
-- url     : https://prove2.me/theorems/e50cbdc9-6e69-4818-8d3e-02d1d54ad008
-- title:
--   Subring Series: frob subst
-- statement:
--   The Subring Series construction uses the frob subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L120-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L120-L125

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
variable {p : ℕ} {hp : p ≠ 0} {σ : K →+* K}

theorem GlobalTheory.SubringSeries.frob_subst {ι : Type} [Finite ι] {a : ι → MvPowerSeries κ K} (ha : ∀ i, constantCoeff (a i) = 0)
    (E : MvPowerSeries ι K) :
    frob p hp σ κ (subst a E) = subst (fun i => frob p hp σ κ (a i)) (map σ E) := by sorry

-- Prove2me | Theorems.hex_f3.hex_12.Thm_GlobalTheory_BiextInhab_parDeg_ne_zero
-- name    : GlobalTheory.BiextInhab.parDeg_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:33:38.891954+00:00
-- url     : https://prove2.me/theorems/f3122c8d-a609-5a80-ba7a-19829e65d7ac
-- title:
--   Biext Inhab: par Deg ne zero
-- statement:
--   The Biext Inhab construction uses the par Deg ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L495-L517
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L495-L517

import Mathlib
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BiextInhab
open MvPowerSeries Formalism.FG.SolveVAux
open GlobalTheory.ThStr Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {l : ℕ} [hl : Fact l.Prime] {d : ℕ}
variable [NeZero d]

theorem GlobalTheory.BiextInhab.parDeg_ne_zero (hd : Even d) {h : ZMod d → MvPowerSeries (ZMod d) ℂ_[l]} (hh : IsInv l h) {M : ℕ} (hM : M ≠ 0)
    (par : Bool) {n : ZMod d →₀ ℕ} (hn : coeff n (beOf M h) ≠ 0) : parDeg par n ≠ 0 := by sorry

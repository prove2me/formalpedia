-- Prove2me | Theorems.hex_f6.hex_ce.Thm_GlobalTheory_BiextInhab_norm_subst_sub_le
-- name    : GlobalTheory.BiextInhab.norm_subst_sub_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:33:39.383353+00:00
-- url     : https://prove2.me/theorems/f6ce2e02-b830-55d4-9f83-328170562dde
-- title:
--   Biext Inhab: norm subst sub le
-- statement:
--   The Biext Inhab construction uses the norm subst sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L228-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L228-L255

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
open Formalism.G
variable {l : ℕ} [hl : Fact l.Prime] {d : ℕ} {τ : Type}
variable [NeZero d]

theorem GlobalTheory.BiextInhab.norm_subst_sub_le {P Q : ZMod d → MvPowerSeries τ ℤ_[l]} (hP : ∀ i, constantCoeff (P i) = 0)
    (hQ : ∀ i, constantCoeff (Q i) = 0) (h : ∀ i, (l : MvPowerSeries τ ℤ_[l]) ∣ P i - Q i) (j : ZMod d) (n : τ →₀ ℕ) :
    ‖coeff n (subst (fun i => map PadicInt.Coe.ringHom (P i)) (laK ℚ_[l] l d j) -
      subst (fun i => map PadicInt.Coe.ringHom (Q i)) (laK ℚ_[l] l d j))‖ ≤ ‖(l : ℚ_[l])‖ := by sorry

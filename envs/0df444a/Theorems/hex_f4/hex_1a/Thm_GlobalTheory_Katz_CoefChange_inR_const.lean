-- Prove2me | Theorems.hex_f4.hex_1a.Thm_GlobalTheory_Katz_CoefChange_inR_const
-- name    : GlobalTheory.Katz.CoefChange.inR_const
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:25:40.045611+00:00
-- url     : https://prove2.me/theorems/f41a1ffc-d23f-5176-8e31-ba17f32aec35
-- title:
--   Coef Change: in R const
-- statement:
--   The Coef Change construction uses the in R const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapCoboundarySwapPullbackCommute.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapCoboundarySwapPullbackCommute.lean#L54-L57

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_3b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapCoboundarySwapPullbackCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory
open GlobalTheory.Katz
open GlobalTheory.Katz.CoefChange
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ} {τ : Type}

theorem GlobalTheory.Katz.CoefChange.inR_const {f : MvPowerSeries (Fin d) R} (hf : constantCoeff f = 0) :
    constantCoeff (inR f) = 0 := by sorry

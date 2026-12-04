-- Prove2me | Theorems.hex_fb.hex_08.Thm_P2M_GlobalTheory_WindowIso_____a49d8576621b
-- name    : P2M_GlobalTheory_WindowIso_____a49d8576621b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:48:11.421562+00:00
-- url     : https://prove2.me/theorems/fb08ac6a-8280-5845-a316-5f8684b3a381
-- title:
--   P2 M Global Theory Window Iso     a49d8576621b: P2 M Global Theory Window Iso     a49d8576621b
-- statement:
--   The P2 M Global Theory Window Iso     a49d8576621b construction uses the P2 M Global Theory Window Iso     a49d8576621b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoWindowsOfMatrixCongrModTau.lean#L139-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoWindowsOfMatrixCongrModTau.lean#L139-L155

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_ef.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfFrobeniusSemilinearEquationExistsUniqueStatement
import Definitions.hex_e1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoWindowsOfMatrixCongrModTau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.WindowIso
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {ε : PreTilt O p} (F : BFrame ε)

theorem P2M_GlobalTheory_WindowIso_____a49d8576621b : F.σ F.τ = p * F.τ := by sorry

alias «GlobalTheory».«WindowIso».«σ_τ» := P2M_GlobalTheory_WindowIso_____a49d8576621b

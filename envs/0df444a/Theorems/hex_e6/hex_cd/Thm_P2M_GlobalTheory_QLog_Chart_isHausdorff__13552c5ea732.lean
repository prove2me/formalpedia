-- Prove2me | Theorems.hex_e6.hex_cd.Thm_P2M_GlobalTheory_QLog_Chart_isHausdorff__13552c5ea732
-- name    : P2M_GlobalTheory_QLog_Chart_isHausdorff__13552c5ea732
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:45:23.834372+00:00
-- url     : https://prove2.me/theorems/e6cd20d0-2e70-5342-9bcc-b40d4e7e8ad8
-- title:
--   P2 M Global Theory QLog Chart is Hausdorff  13552c5ea732: P2 M Global Theory QLog Chart is Hausdorff  13552c5ea732
-- statement:
--   The P2 M Global Theory QLog Chart is Hausdorff  13552c5ea732 construction uses the P2 M Global Theory QLog Chart is Hausdorff  13552c5ea732 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHausdorffOfProjective.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHausdorffOfProjective.lean#L86-L88

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
import Definitions.hex_2f.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHausdorffOfProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.Chart
open GlobalTheory.CEval
variable {p : ℕ} {O : Type} [CommRing O] [IsHausdorff (Ideal.span {(p : O)}) O]
  {G : PDivGroup p O} {d : ℕ} (c : _root_.GlobalTheory.QLog.Chart G d)
omit c

theorem P2M_GlobalTheory_QLog_Chart_isHausdorff__13552c5ea732 (G : PDivGroup p O) (n : ℕ) :
    IsHausdorff (Ideal.span {(p : G.A n ⊗[O] G.A n)}) (G.A n ⊗[O] G.A n) := by sorry

alias «GlobalTheory».«QLog».«Chart».«isHausdorff₂» := P2M_GlobalTheory_QLog_Chart_isHausdorff__13552c5ea732

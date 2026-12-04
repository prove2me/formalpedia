-- Prove2me | Theorems.hex_ea.hex_f1.Thm_GlobalTheory_Proof_subst_one_add_X_pow_log_eq_nsmul_subst_pow_log
-- name    : GlobalTheory.Proof.subst_one_add_X_pow_log_eq_nsmul.subst_pow_log
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:41:02.731827+00:00
-- url     : https://prove2.me/theorems/eaf17a37-38f1-5db4-88ee-9a1eb9351ec6
-- title:
--   subst one add X pow log eq nsmul: subst pow log
-- statement:
--   The subst one add X pow log eq nsmul construction uses the subst pow log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstOneAddXPowLogEqNsmul.lean#L9-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstOneAddXPowLogEqNsmul.lean#L9-L24

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Definitions.hex_a1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstOneAddXPowLogEqNsmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.FormalCalc
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.subst_one_add_X_pow_log_eq_nsmul

theorem GlobalTheory.Proof.subst_one_add_X_pow_log_eq_nsmul.subst_pow_log (B Q : Type) [CommRing B] [CommRing Q] [Algebra B Q] [Algebra ℚ Q] (m : ℕ) :
    subst (up Q (fun _ : Unit => ((1 + X ()) ^ m - 1 : MvPowerSeries Unit B)))
      (PowerSeries.log Q : MvPowerSeries Unit Q)
      = (m : Q) • (PowerSeries.log Q : MvPowerSeries Unit Q) := by sorry

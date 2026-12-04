-- Prove2me | Theorems.hex_db.hex_b4.Thm_GlobalTheory_PDivGroup_dvd_of_forall_omega_dvd
-- name    : GlobalTheory.PDivGroup.dvd_of_forall_omega_dvd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:46:51.218481+00:00
-- url     : https://prove2.me/theorems/dbb4ba5a-3be6-586b-b12a-ec50cdf51918
-- title:
--   PDiv Group: dvd of forall omega dvd
-- statement:
--   The PDiv Group construction uses the dvd of forall omega dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvdOfForallInvariantDifferentialDvd.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvdOfForallInvariantDifferentialDvd.lean#L9-L18

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_cd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveDvdOfForallDualDvdStatement
import Definitions.hex_d6.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfForallInvariantDifferentialDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.PDivGroup

theorem GlobalTheory.PDivGroup.dvd_of_forall_omega_dvd : ∀ (p : ℕ) (O : Type) [CommRing O] (G : PDivGroup p O) (n : ℕ)
    (a : O) (b : G.A n),
    (∀ (w : G.dual.omega) (φ : CartierDual O (G.A n)), dUnit O φ = w.1 n → a ∣ φ b) →
      (∃ z, b = a • z) ∧ ∀ w : G.dual.omega, ∃ φ : CartierDual O (G.A n), dUnit O φ = w.1 n := by sorry

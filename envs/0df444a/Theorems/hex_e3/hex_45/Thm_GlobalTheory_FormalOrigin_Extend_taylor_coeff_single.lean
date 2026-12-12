-- Prove2me | Theorems.hex_e3.hex_45.Thm_GlobalTheory_FormalOrigin_Extend_taylor_coeff_single
-- name    : GlobalTheory.FormalOrigin.Extend.taylor_coeff_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:19:45.744997+00:00
-- url     : https://prove2.me/theorems/e3451fc2-3639-5888-b9dc-ea649f37da99
-- title:
--   Extend: taylor coeff single
-- statement:
--   The Extend construction uses the taylor coeff single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSingleDerivationTaylorPowerSeries.lean#L23-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSingleDerivationTaylorPowerSeries.lean#L23-L36

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_e5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallMemFilt
import Definitions.hex_97.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSingleDerivationTaylorPowerSeries
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_e5.hex_45.Thm_ReciprocityTheory_AnForm_R_JacobianCriterionAlt_taylor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.Extend
open GlobalTheory GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.Extend

theorem GlobalTheory.FormalOrigin.Extend.taylor_coeff_single (A B : Type) [CommRing A] [CommRing B] [Algebra ℚ B] (n : ℕ) (ev : A →+* B)
    (ds : Fin n → Derivation ℤ A A) (j : Fin n) (f : A) :
    MvPowerSeries.coeff (Finsupp.single j 1) (taylor ev (fun i => ⇑(ds i)) f) = ev (ds j f) := by sorry

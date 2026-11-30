-- Prove2me | Theorems.hex_f0.hex_72.Thm_GlobalTheory_SimBound_not_dvd_of_padicNorm
-- name    : GlobalTheory.SimBound.not_dvd_of_padicNorm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:10:49.99713+00:00
-- url     : https://prove2.me/theorems/f072be1f-268b-54c2-acb5-1e42432ba8a3
-- title:
--   Sim Bound: not dvd of padic Norm
-- statement:
--   The Sim Bound construction uses the not dvd of padic Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimilitudeFactorFormGroupBoundedOfTestSupport.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimilitudeFactorFormGroupBoundedOfTestSupport.lean#L36-L41

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_af.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeFactorFormGroupBoundedOfTestSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open GlobalTheory GlobalTheory.SimBound

theorem GlobalTheory.SimBound.not_dvd_of_padicNorm (p : ℕ) [Fact p.Prime] {r : ℚ} (hr : padicNorm p r = 1) :
    ¬ (p : ℤ) ∣ r.num ∧ ¬ (p : ℤ) ∣ (r.den : ℤ) := by sorry

-- Prove2me | Theorems.hex_e0.hex_e9.Thm_GlobalTheory_RayDescent_dvd_intNorm_sub_one
-- name    : GlobalTheory.RayDescent.dvd_intNorm_sub_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:13:44.050864+00:00
-- url     : https://prove2.me/theorems/e0e9870f-7a2a-55cd-b257-ff9900e2d433
-- title:
--   Ray Descent: dvd int Norm sub one
-- statement:
--   The Ray Descent construction uses the dvd int Norm sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ContainsRayFieldComp.lean#L8-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ContainsRayFieldComp.lean#L8-L53

import Mathlib
import Definitions.hex_50.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RayFieldTheta
import Definitions.hex_f0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContainsRayFieldComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.RayDescent

theorem GlobalTheory.RayDescent.dvd_intNorm_sub_one (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] (n : ℕ)
    (a : 𝓞 E) (h : (n : 𝓞 E) ∣ a - 1) : (n : 𝓞 K) ∣ Algebra.intNorm (𝓞 K) (𝓞 E) a - 1 := by sorry

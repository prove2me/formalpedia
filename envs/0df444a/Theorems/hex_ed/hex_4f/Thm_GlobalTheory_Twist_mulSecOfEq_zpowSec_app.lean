-- Prove2me | Theorems.hex_ed.hex_4f.Thm_GlobalTheory_Twist_mulSecOfEq_zpowSec_app
-- name    : GlobalTheory.Twist.mulSecOfEq_zpowSec_app
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:02:10.290105+00:00
-- url     : https://prove2.me/theorems/ed4f8bd0-3a77-46a8-b033-e9ad376671a1
-- title:
--   Twist: mul Sec Of Eq zpow Sec app
-- statement:
--   The Twist construction uses the mul Sec Of Eq zpow Sec app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallyExistsResMEqMulSecOfEqZpowSec.lean#L77-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallyExistsResMEqMulSecOfEqZpowSec.lean#L77-L83

import Mathlib
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self)
open GlobalTheory
open GlobalTheory.Twist
variable {X : Scheme.{0}} {F : X.Modules} {L : LB X} {m n : ℤ}

theorem GlobalTheory.Twist.mulSecOfEq_zpowSec_app (σ : LB.Sec (lbZPow L m)) {a b c : ℕ} (hc : c = a + b) {d e : ℤ}
    (h₁ : n + a * m = d) (h₂ : d + b * m = e) (h₃ : n + c * m = e) {V : X.Opens}
    (t : Γ(twistZ F L n, V)) :
    (mulSecOfEq F (zpowSec σ b) h₂).app V ((mulSecOfEq F (zpowSec σ a) h₁).app V t) =
      (mulSecOfEq F (zpowSec σ c) h₃).app V t := by sorry

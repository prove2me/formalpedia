-- Prove2me | Theorems.hex_dc.hex_c8.Thm_GlobalTheory_TiltAlgClosed_exists_root_preTilt
-- name    : GlobalTheory.TiltAlgClosed.exists_root_preTilt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T17:27:51.22194+00:00
-- url     : https://prove2.me/theorems/dcc85095-728f-4843-a4e9-b7baee3db9e3
-- title:
--   Tilt Alg Closed: exists root pre Tilt
-- statement:
--   The Tilt Alg Closed construction uses the exists root pre Tilt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAlgClosedTiltFieldAndValuationRing.lean#L109-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAlgClosedTiltFieldAndValuationRing.lean#L109-L145

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Ideal
open GlobalTheory GlobalTheory.TiltAlgClosed
variable {O : Type*} (K : Type*) [CommRing O] [IsDomain O] [ValuationRing O] [Field K]
  [IsAlgClosed K] [Algebra O K] [IsFractionRing O K] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : O)]
include K

theorem GlobalTheory.TiltAlgClosed.exists_root_preTilt {P : (PreTilt O p)[X]} (hP : P.Monic) (hd0 : P.natDegree ≠ 0) :
    ∃ x, P.eval x = 0 := by sorry

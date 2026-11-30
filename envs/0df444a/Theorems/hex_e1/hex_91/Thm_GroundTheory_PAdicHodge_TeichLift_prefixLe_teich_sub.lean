-- Prove2me | Theorems.hex_e1.hex_91.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_teich_sub
-- name    : GroundTheory.PAdicHodge.TeichLift.prefixLe_teich_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:49:44.274433+00:00
-- url     : https://prove2.me/theorems/e191a47f-76a9-5dd8-a206-8d2fce89ea81
-- title:
--   Teich Lift: prefix Le teich sub
-- statement:
--   The Teich Lift construction uses the prefix Le teich sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L27-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L27-L44

import Mathlib
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)

theorem GroundTheory.PAdicHodge.TeichLift.prefixLe_teich_sub {a c : L} {B η : ℝ} (ha : ‖a‖ ≤ B) (hc : ‖c‖ ≤ B) (hac : ‖a - c‖ ≤ η)
    (hη : 0 ≤ η) (hηB : η ≤ B) (k : ℕ) :
    T.PrefixLe (T.teich a - T.teich c) k
      (B ^ (1 - ((p ^ k : ℕ) : ℝ)⁻¹) * η ^ ((p ^ k : ℕ) : ℝ)⁻¹) := by sorry

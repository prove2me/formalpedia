-- Prove2me | Theorems.hex_f8.hex_0d.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_sub_of_coeff_close
-- name    : GroundTheory.PAdicHodge.TeichLift.prefixLe_sub_of_coeff_close
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:37:08.620164+00:00
-- url     : https://prove2.me/theorems/f80d61db-2500-4ccd-9e5b-9444225bf318
-- title:
--   Teich Lift: prefix Le sub of coeff close
-- statement:
--   The Teich Lift construction uses the prefix Le sub of coeff close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L46-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L46-L66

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

theorem GroundTheory.PAdicHodge.TeichLift.prefixLe_sub_of_coeff_close {u v : Γ} {n : ℕ} {B η : ℝ} (hη : 0 ≤ η) (hηB : η ≤ B)
    (hu : ∀ i ≤ n, ‖T.coeff u i‖ ≤ B) (hv : ∀ i ≤ n, ‖T.coeff v i‖ ≤ B)
    (huv : ∀ i ≤ n, ‖T.coeff u i - T.coeff v i‖ ≤ η) :
    T.PrefixLe (u - v) n (B ^ (1 - ((p ^ n : ℕ) : ℝ)⁻¹) * η ^ ((p ^ n : ℕ) : ℝ)⁻¹) := by sorry

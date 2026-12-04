-- Prove2me | Theorems.hex_f9.hex_69.Thm_GroundTheory_PAdicHodge_TeichLift_isUnit_ofRad_of_no_point
-- name    : GroundTheory.PAdicHodge.TeichLift.isUnit_ofRad_of_no_point
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:47:25.938466+00:00
-- url     : https://prove2.me/theorems/f9699fd5-7221-566a-91fa-e6c0a93fe8f9
-- title:
--   Teich Lift: is Unit of Rad of no point
-- statement:
--   The Teich Lift construction uses the is Unit of Rad of no point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BoundOfEventuallyAntitone.lean#L141-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BoundOfEventuallyAntitone.lean#L141-L156

import Mathlib
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_1a.hex_ee.Def_GroundTheory_PAdicHodge_BoundOfEventuallyAntitone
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]
variable (hRE : T.RootExists)
include hRE

theorem GroundTheory.PAdicHodge.TeichLift.isUnit_ofRad_of_no_point {w : T.RobbaExt ρ0} (hw0 : w ≠ 0)
    (hw : ∀ Q : T.Pt, ∀ hQ : T.ptRad Q.1 ≤ (ρ0 : ℝ) / 2,
      T.ptEval Q.2 (hQ.trans (half_le_self ρ0.2.1.le)) w ≠ 0) :
    IsUnit (T.ofRad ρ0 w) := by sorry

-- Prove2me | Theorems.hex_f7.hex_ea.Thm_GroundTheory_PAdicHodge_TeichLift_exists_bezout_ann
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_bezout_ann
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:46:01.68795+00:00
-- url     : https://prove2.me/theorems/f7ea7a33-c9e9-5ddb-918d-d38a6076f992
-- title:
--   Teich Lift: exists bezout ann
-- statement:
--   The Teich Lift construction uses the exists bezout ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnnPt.lean#L227-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnnPt.lean#L227-L233

import Mathlib
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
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
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable (hr : T.ptRad ξ ∈ Set.Icc (σ0 : ℝ) ρ0)

theorem GroundTheory.PAdicHodge.TeichLift.exists_bezout_ann {x : T.Ann ρ0 σ0} (hx : T.annEval hξ hr x ≠ 0) :
    ∃ a b : T.Ann ρ0 σ0, a * T.ξAnn ξ + b * x = 1 := by sorry

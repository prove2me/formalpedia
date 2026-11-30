-- Prove2me | Theorems.hex_fb.hex_e1.Thm_GroundTheory_PAdicHodge_TeichLift_TeichIso_tildeMap_tildeFrob
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichIso.tildeMap_tildeFrob
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:18:50.640161+00:00
-- url     : https://prove2.me/theorems/fbe1a5f2-57c2-5534-9475-ce109dd4bfb8
-- title:
--   Teich Iso: tilde Map tilde Frob
-- statement:
--   The Teich Iso construction uses the tilde Map tilde Frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaIsoLift.lean#L318-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaIsoLift.lean#L318-L321

import Mathlib
import Definitions.hex_89.hex_7e.Def_GroundTheory_PAdicHodge_ExtRobbaOrd
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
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
open GroundTheory.PAdicHodge.TeichLift.TeichIso
variable {T}
variable (G : T.TeichIso)
variable (ρ0 : Set.Ioo (0 : ℝ) 1)
variable {ρ0}
variable (F : T.TeichFrob)

theorem GroundTheory.PAdicHodge.TeichLift.TeichIso.tildeMap_tildeFrob (h : ∀ x, G.ψ (F.φ x) = F.φ (G.ψ x)) (x : T.RobbaTilde) :
    G.tildeMap (F.tildeFrob x) = F.tildeFrob (G.tildeMap x) := by sorry

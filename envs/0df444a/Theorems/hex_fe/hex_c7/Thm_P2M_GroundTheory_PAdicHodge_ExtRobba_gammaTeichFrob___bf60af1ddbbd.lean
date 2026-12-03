-- Prove2me | Theorems.hex_fe.hex_c7.Thm_P2M_GroundTheory_PAdicHodge_ExtRobba_gammaTeichFrob___bf60af1ddbbd
-- name    : P2M_GroundTheory_PAdicHodge_ExtRobba_gammaTeichFrob___bf60af1ddbbd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:31:44.656978+00:00
-- url     : https://prove2.me/theorems/fec76e72-c0d7-5e49-a6a1-67f6a7669b8e
-- title:
--   P2 M Ground Theory PAdic Hodge Ext Robba gamma Teich Frob   bf60af1ddbbd: P2 M Ground Theory PAdic Hodge Ext Robba gamma Teich Frob   bf60af1ddbbd
-- statement:
--   The P2 M Ground Theory PAdic Hodge Ext Robba gamma Teich Frob   bf60af1ddbbd construction uses the P2 M Ground Theory PAdic Hodge Ext Robba gamma Teich Frob   bf60af1ddbbd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaLift.lean#L256-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaLift.lean#L256-L258

import Mathlib
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_c2.hex_81.Def_GroundTheory_PAdicHodge_ExtRobbaLift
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
open IsLocalRing
open GroundTheory.PAdicHodge.ExtRobba
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
variable (σ : K →+* K) (hσn : ∀ x, ‖σ x‖ = ‖x‖)
variable (a : ℕ) (hσr : ∀ x : K, ‖x‖ ≤ 1 → ‖σ x - x ^ p ^ a‖ < 1)
variable {ϖ : normInteger K} (hϖ : Irreducible ϖ)
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharP L p] [PerfectRing L p]
variable (ι : ResidueField (normInteger K) →+* L) (hι : ∀ a, ‖ι a‖ ≤ 1)

theorem P2M_GroundTheory_PAdicHodge_ExtRobba_gammaTeichFrob___bf60af1ddbbd (x : Gamma p ι) :
    (gammaTeichFrob p σ hσn a hσr hϖ ι hι).φ x =
      gammaPhi p ι a (intFrob σ hσn) (residue_intFrob p σ hσn a hσr) x := by sorry

alias «GroundTheory».«PAdicHodge».«ExtRobba».«gammaTeichFrob_φ» := P2M_GroundTheory_PAdicHodge_ExtRobba_gammaTeichFrob___bf60af1ddbbd

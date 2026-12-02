-- Prove2me | Theorems.hex_ea.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_evalCone_conj_b3d7dd3e049d
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_evalCone_conj_b3d7dd3e049d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:38:42.383159+00:00
-- url     : https://prove2.me/theorems/eafb0b4b-93e0-5570-940b-5e9b9aedc719
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close eval Cone conj b3d7dd3e049d: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close eval Cone conj b3d7dd3e04
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close eval Cone conj b3d7dd3e049d construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close eval Cone conj b3d7dd3e049d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/EvalConeConj.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/EvalConeConj.lean#L18-L23

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_ad.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_EvalConeConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
omit [Fintype ι] [DecidableEq ι]

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_evalCone_conj_b3d7dd3e049d (z : Cone n ℂ) (f : MvPolynomial (Coord n) ℤ) :
    evalCone (fun k i ↦ starRingEnd ℂ (z k i)) f = starRingEnd ℂ (evalCone z f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«evalCone_conj» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_evalCone_conj_b3d7dd3e049d

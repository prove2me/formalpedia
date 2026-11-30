-- Prove2me | Theorems.hex_dc.hex_bf.Thm_GlobalTheory_ExpBallNhds_exp_local_algebra
-- name    : GlobalTheory.ExpBallNhds.exp_local_algebra
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:10:41.730658+00:00
-- url     : https://prove2.me/theorems/dcbfa448-e821-5866-8aa3-355525056173
-- title:
--   Exp Ball Nhds: exp local algebra
-- statement:
--   The Exp Ball Nhds construction uses the exp local algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExpBallUMemNhds.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExpBallUMemNhds.lean#L9-L20

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_7e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpBallUMemNhds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ExpBallNhds

theorem GlobalTheory.ExpBallNhds.exp_local_algebra (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] :
    (∃ S ∈ 𝓝 (0 : A), Set.InjOn (NormedSpace.exp : A → A) S) ∧
      Filter.map (NormedSpace.exp : A → A) (𝓝 0) = 𝓝 1 := by sorry

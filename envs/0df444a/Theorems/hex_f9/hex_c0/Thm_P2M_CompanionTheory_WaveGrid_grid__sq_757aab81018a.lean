-- Prove2me | Theorems.hex_f9.hex_c0.Thm_P2M_CompanionTheory_WaveGrid_grid__sq_757aab81018a
-- name    : P2M_CompanionTheory_WaveGrid_grid__sq_757aab81018a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:43:59.658271+00:00
-- url     : https://prove2.me/theorems/f9c0c766-81eb-5758-981e-301232db0cf2
-- title:
--   P2 M Companion Theory Wave Grid grid  sq 757aab81018a: P2 M Companion Theory Wave Grid grid  sq 757aab81018a
-- statement:
--   The P2 M Companion Theory Wave Grid grid  sq 757aab81018a construction uses the P2 M Companion Theory Wave Grid grid  sq 757aab81018a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/FourLeOfFive.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/FourLeOfFive.lean#L18-L26

import Definitions.hex_ff.hex_9d.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_Bridge
import Definitions.hex_77.hex_f1.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_NqMovedExample
import Definitions.hex_04.hex_4f.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_InterlacingGrids_ProgYInjective
import Definitions.hex_b2.hex_ad.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_FourLeOfFive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Finset GroundTheory.BlockD.FourierDecayAlt.WaveGridLiftGrid

theorem P2M_CompanionTheory_WaveGrid_grid__sq_757aab81018a (P : M.Par) (b : ℝ) (N : ℕ) (hb : 0 ≤ b) (hTT : 0 < P.T * P.T') :
    (4 / 3 : ℝ) ^ N * (b ^ (8 * P.r + 20) / (P.T * P.T')) ≤ gridΛ P b N ^ 2 := by sorry

alias «CompanionTheory».«WaveGrid».«gridΛ_sq» := P2M_CompanionTheory_WaveGrid_grid__sq_757aab81018a

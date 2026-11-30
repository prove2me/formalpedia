-- Prove2me | Theorems.hex_fc.hex_91.Thm_GlobalTheory_HTW_WordData_jumps_mem_box
-- name    : GlobalTheory.HTW.WordData.jumps_mem_box
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:54:05.100807+00:00
-- url     : https://prove2.me/theorems/fc91fd76-17e6-58a7-9ac2-aa77504a7256
-- title:
--   Word Data: jumps mem box
-- statement:
--   The Word Data construction uses the jumps mem box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/JumpsMemBoxNegMH.lean#L10-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/JumpsMemBoxNegMH.lean#L10-L32

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JumpsMemBoxNegMH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory

theorem GlobalTheory.HTW.WordData.jumps_mem_box {n : ℕ} (W : WordData n) (hsz : ∀ i, 0 ≤ W.sz i) (hT : W.T1) :
    ∀ i, ∀ u ∈ W.J1 i, -(W.Mi i : ℤ) ≤ u ∧ u ≤ W.hi i := by sorry

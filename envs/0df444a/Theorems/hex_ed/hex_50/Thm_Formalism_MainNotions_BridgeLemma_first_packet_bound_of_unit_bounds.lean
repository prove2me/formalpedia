-- Prove2me | Theorems.hex_ed.hex_50.Thm_Formalism_MainNotions_BridgeLemma_first_packet_bound_of_unit_bounds
-- name    : Formalism.MainNotions.BridgeLemma.first_packet_bound_of_unit_bounds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:02:01.816459+00:00
-- url     : https://prove2.me/theorems/ed50fb0b-12d3-4dbb-b226-40f707688132
-- title:
--   Bridge Lemma: first packet bound of unit bounds
-- statement:
--   The Bridge Lemma construction uses the first packet bound of unit bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L107-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L107-L175

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
variable (D : D7)

theorem Formalism.MainNotions.BridgeLemma.first_packet_bound_of_unit_bounds (large₂ : SizeData₂ D) {cL c C : ℝ}
    (h0 : SplitsE D (D.host.g 0)) (h1 : SplitsE D (D.host.g 1))
    (h2a : UnitaryVolumeMass.c2aG D) (hB3 : ∀ u u', UnitaryVolumeMass.LoopPairSumBound D u u' cL) (hN : ∀ u u', NGOneAt D large₂ u u' C)
    (hk : 3 ≤ (cL - c) * (D.R.k : ℝ) * Real.log (D.R.k : ℝ)) (hL : 3 ≤ (D.R.m : ℝ) ^ 5 * large₂.sc.L) :
    UnitaryVolumeMass.NonGenericKernelBound D large₂ c (C + 1) := by sorry

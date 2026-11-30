-- Prove2me | Theorems.hex_ff.hex_25.Thm_Formalism_MainNotions_RotatedPoints_weighted_uniform_rotated_of_expansion
-- name    : Formalism.MainNotions.RotatedPoints.weighted_uniform_rotated_of_expansion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:50:14.519063+00:00
-- url     : https://prove2.me/theorems/ff2567b6-5875-406d-92ad-f902808aefb2
-- title:
--   Rotated Points: weighted uniform rotated of expansion
-- statement:
--   The Rotated Points construction uses the weighted uniform rotated of expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/WeightedUniformRotatedOfExpansion.lean#L165-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/WeightedUniformRotatedOfExpansion.lean#L165-L170

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_06.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedUniformRotatedOfExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.RotatedPoints
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.S.Pv.Frames

theorem Formalism.MainNotions.RotatedPoints.weighted_uniform_rotated_of_expansion (h : WeightedExpansionRotated) : WeightedBoundRotatedUniform := by sorry

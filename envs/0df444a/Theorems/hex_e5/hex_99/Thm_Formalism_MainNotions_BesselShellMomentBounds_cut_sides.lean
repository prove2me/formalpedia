-- Prove2me | Theorems.hex_e5.hex_99.Thm_Formalism_MainNotions_BesselShellMomentBounds_cut_sides
-- name    : Formalism.MainNotions.BesselShellMomentBounds.cut_sides
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:02:36.650909+00:00
-- url     : https://prove2.me/theorems/e5991aec-acdf-49df-887b-25344d0c1b20
-- title:
--   Bessel Shell Moment Bounds: cut sides
-- statement:
--   The Bessel Shell Moment Bounds construction uses the cut sides property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L418-L430
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L418-L430

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.Pv.Frames

theorem Formalism.MainNotions.BesselShellMomentBounds.cut_sides {x x' a b y : ℝ} (hmin : min (-x) (-x') < a) (hmax : b < max (-x) (-x')) (hy : y ∈ Set.Icc a b)
    (hd : 2 ≤ |y + x| ∧ 2 ≤ |y + x'|) : 2 ≤ y + max x x' ∧ y + min x x' ≤ -2 := by sorry

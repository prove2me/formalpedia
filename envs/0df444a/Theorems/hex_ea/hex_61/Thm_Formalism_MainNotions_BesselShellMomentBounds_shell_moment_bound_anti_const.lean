-- Prove2me | Theorems.hex_ea.hex_61.Thm_Formalism_MainNotions_BesselShellMomentBounds_shell_moment_bound_anti_const
-- name    : Formalism.MainNotions.BesselShellMomentBounds.shell_moment_bound_anti_const
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:52:15.705728+00:00
-- url     : https://prove2.me/theorems/ea61b032-c3e3-5d2f-bc71-1fc14c3383fd
-- title:
--   Bessel Shell Moment Bounds: shell moment bound anti const
-- statement:
--   The Bessel Shell Moment Bounds construction uses the shell moment bound anti const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L2581-L2589
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L2581-L2589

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
open scoped InnerProductSpace
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.S.Pv.Frames

theorem Formalism.MainNotions.BesselShellMomentBounds.shell_moment_bound_anti_const (D : D7) (Ch Cg Cq C1 C1' C2 : ℝ) (hCg : 1 ≤ Cg) (h0 : 0 < C1) (h : C1 ≤ C1')
    (ha : ShellMomentBound D Ch Cg Cq C1 C2) : ShellMomentBound D Ch Cg Cq C1' C2 := by sorry

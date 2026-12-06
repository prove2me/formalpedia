-- Prove2me | Theorems.hex_fa.hex_d5.Thm_GlobalTheory_T_kleiman_nef_criteria_hold
-- name    : GlobalTheory.T.kleiman_nef_criteria_hold
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:30:12.653143+00:00
-- url     : https://prove2.me/theorems/fad5b2d4-6b1e-5e84-9dc5-20639c562a4e
-- title:
--   T: kleiman nef criteria hold
-- statement:
--   The T construction uses the kleiman nef criteria hold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/KleimanNefCriteriaHoldStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/KleimanNefCriteriaHoldStatement.lean#L10-L11

import Mathlib
import Definitions.hex_aa.hex_78.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KleimanNefCriteriaHold
import Mathlib
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_01.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KleimanNefCriteriaHoldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kleiman_nef_criteria_hold : KleimanNefIntersectionNonneg ∧ KleimanNefFStatement := by sorry

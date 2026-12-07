-- Prove2me | Theorems.hex_eb.hex_19.Thm_period_ring_base_DualB_tie_qB
-- name    : period_ring_base.DualB.tie_qB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:17:03.027421+00:00
-- url     : https://prove2.me/theorems/eb19e418-f7bf-544a-9cb4-510f25c0e44f
-- title:
--   Dual B: tie q B
-- statement:
--   The Dual B construction uses the tie q B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/TiltedDrinfeld/TieQB.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/TiltedDrinfeld/TieQB.lean#L22-L23

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_f2.hex_97.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_TieQB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open period_ring_base period_ring_base.DualB
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P} (T : LocTied6 l P AI)

theorem period_ring_base.DualB.tie_qB (q : ℚ_[l]) : T.eB (algebraMap ℚ_[l] P.R.B q) = period_ring_base.qB l q := by sorry

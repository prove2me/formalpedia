-- Prove2me | Theorems.hex_e3.hex_70.Thm_GlobalTheory_VacuumMove_pullB_mem
-- name    : GlobalTheory.VacuumMove.pullB_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:58:09.881673+00:00
-- url     : https://prove2.me/theorems/e3703208-9de3-526b-8890-5c4187efa537
-- title:
--   Vacuum Move: pull B mem
-- statement:
--   The Vacuum Move construction uses the pull B mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntertwinerSelfDualVacuumIsVacuum.lean#L257-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntertwinerSelfDualVacuumIsVacuum.lean#L257-L292

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatumStatement
import Definitions.hex_a6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniquenessStatement
import Definitions.hex_b1.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntertwinerSelfDualVacuumIsVacuum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.VacuumMove
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' r : ℕ}
  {b : Fin r → Matrix (Fin N') (Fin N) D.host.E}

theorem GlobalTheory.VacuumMove.pullB_mem (htr : TraceMapNormalisation D) (hb : Orthonormal D b) (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hch : ∀ ω ∈ lamOf D cc δ, ∃ n : ℤ,
      (Real.sqrt D.host.d : ℂ) / 2 * (ω * starRingEnd ℂ ω / (area (lamOf D cc δ) : ℂ)) = n ∧
      ∀ z, (-1 : ℂ) ^ n * U1 (lamOf D cc δ) ω g z = g z) :
    pullB D (tor0 D cc δ) b g ∈ ThSp D (tor0 D cc δ) (LaB D (tor0 D cc δ) b) := by sorry

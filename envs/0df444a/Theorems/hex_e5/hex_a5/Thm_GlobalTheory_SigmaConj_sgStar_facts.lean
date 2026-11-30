-- Prove2me | Theorems.hex_e5.hex_a5.Thm_GlobalTheory_SigmaConj_sgStar_facts
-- name    : GlobalTheory.SigmaConj.sgStar_facts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:57:41.313648+00:00
-- url     : https://prove2.me/theorems/e5a5809c-7627-5e67-bdd4-20eea090f92f
-- title:
--   Sigma Conj: sg Star facts
-- statement:
--   The Sigma Conj construction uses the sg Star facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisTaylorSeriesCanonicalOddThetaAll.lean#L516-L545
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisTaylorSeriesCanonicalOddThetaAll.lean#L516-L545

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_11.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsMulEqPolynomialWeierstrassP
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_81.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisTaylorSeriesCanonicalOddThetaAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Topology
open Filter
noncomputable section
open GlobalTheory GlobalTheory.SigmaConj
variable (L : PeriodPair)
variable {L} {f : ℂ → ℂ} {k α : ℂ} {N : ℕ}

theorem GlobalTheory.SigmaConj.sgStar_facts (L : PeriodPair) (Λ : AddSubgroup ℂ) (hL : ∀ z, z ∈ Λ ↔ z ∈ L.lattice) :
    ∃ (f : Ent) (s k : ℂ), f.1 = sgStar Λ ∧ deriv f.1 0 = 1 ∧ (∀ z, f.1 (-z) = -f.1 z) ∧
      (∀ z, f.1 z = 0 ↔ z ∈ L.lattice) ∧
      (∀ ω ∈ L.lattice, ∀ z, f.1 (z + ω) ^ 2 =
        f.1 z ^ 2 * Complex.exp (k * (2 * z + ω) * (starRingEnd ℂ) ω)) ∧
      ∀ z ∉ L.lattice, (wE s f).1 z = L.weierstrassP z * f.1 z ^ 2 := by sorry

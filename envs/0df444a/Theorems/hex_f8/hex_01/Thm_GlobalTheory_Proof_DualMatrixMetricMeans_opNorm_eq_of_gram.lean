-- Prove2me | Theorems.hex_f8.hex_01.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_opNorm_eq_of_gram
-- name    : GlobalTheory.Proof.DualMatrixMetricMeans.opNorm_eq_of_gram
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:43:40.792127+00:00
-- url     : https://prove2.me/theorems/f8018ea6-5b2b-5cde-a0e8-9bac12afafdb
-- title:
--   Dual Matrix Metric Means: op Norm eq of gram
-- statement:
--   The Dual Matrix Metric Means construction uses the op Norm eq of gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualMatrixMetricMeans.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualMatrixMetricMeans.lean#L18-L27

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_a3.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_InfinitePlaceDepthSums
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_FreeLiftMetric
import Definitions.hex_70.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMatrixMetricMeans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix MatrixOrder ComplexOrder
open Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.PairingDivisionLocalBalance Formalism.HN GlobalTheory.IndefiniteRowSideFullHecke.InfinitePlaceDepthSums
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.DualMatrixMetricMeans
open scoped Matrix.Norms.L2Operator

theorem GlobalTheory.Proof.DualMatrixMetricMeans.opNorm_eq_of_gram {n p q : Type} [Fintype n] [Fintype p] [Fintype q] [DecidableEq n] [DecidableEq p]
    [DecidableEq q] (B : Matrix n p ℂ) (B' : Matrix n q ℂ) (h : B * Bᴴ = B' * B'ᴴ) :
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)‖ =
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B')‖ := by sorry

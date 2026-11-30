-- Prove2me | Theorems.hex_e7.hex_6a.Thm_QEC_Coding_BDL26CountableEmbeddingExperiment_allFiniteSuccess_prefixStageCost_finite
-- name    : QEC.Coding.BDL26CountableEmbeddingExperiment.allFiniteSuccess_prefixStageCost_finite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T03:56:31.170946+00:00
-- url     : https://prove2.me/theorems/e76a62e4-3d0e-4355-aacf-8063babf3a22
-- title:
--   BDL26 Countable Embedding Experiment: all Finite Success prefix Stage Cost finite
-- statement:
--   Every finite paid prefix is finite on the existing, unchanged success event.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/CountableExperimentCost.lean#L262-L266
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/CountableExperimentCost.lean#L262-L266

import Definitions.hex_51.hex_9c.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentGeometry
import Definitions.hex_1a.hex_a3.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_FiniteExperimentCost
import Definitions.hex_78.hex_5f.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentCost
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26CountableEmbeddingExperiment
open Classical MeasureTheory
open BDL26FiniteEmbeddingExperiment BDL26FiniteTannerSquare BDL26DecodingGraph
open BDL26RandomPerturbation BDL26ReplacementEmbedding
open BDL26RandomPhysicalLocality
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open scoped ENNReal BigOperators

theorem QEC.Coding.BDL26CountableEmbeddingExperiment.allFiniteSuccess_prefixStageCost_finite {L : ℝ} (p : GeometricParameters L)
    {omega : Omega p} (h : omega ∈ allFiniteSuccess p) (N : ℕ) :
    prefixStageCost p N omega < ∞ := by sorry

-- Prove2me | Theorems.hex_f6.hex_26.Thm_QEC_Coding_BDL26CountableEmbeddingExperiment_measurable_streamCostProcess
-- name    : QEC.Coding.BDL26CountableEmbeddingExperiment.measurable_streamCostProcess
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T07:25:24.568702+00:00
-- url     : https://prove2.me/theorems/f62668f9-4b82-49a3-a2ed-c4d06e1768de
-- title:
--   BDL26 Countable Embedding Experiment: measurable stream Cost Process
-- statement:
--   The BDL26 Countable Embedding Experiment construction uses the measurable stream Cost Process property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/CountableExperimentCost.lean#L157-L159
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/CountableExperimentCost.lean#L157-L159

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

theorem QEC.Coding.BDL26CountableEmbeddingExperiment.measurable_streamCostProcess {L : ℝ} (p : GeometricParameters L) :
    Measurable (fun omega : Omega p => fun i => streamStageCost p i omega) := by sorry

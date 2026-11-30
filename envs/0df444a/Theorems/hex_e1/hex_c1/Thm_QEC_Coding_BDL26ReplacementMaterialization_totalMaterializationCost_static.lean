-- Prove2me | Theorems.hex_e1.hex_c1.Thm_QEC_Coding_BDL26ReplacementMaterialization_totalMaterializationCost_static
-- name    : QEC.Coding.BDL26ReplacementMaterialization.totalMaterializationCost_static
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T03:44:45.353818+00:00
-- url     : https://prove2.me/theorems/e1c18cb3-6890-4b27-be9b-5fb3e2a47126
-- title:
--   BDL26 Replacement Materialization: total Materialization Cost static
-- statement:
--   The BDL26 Replacement Materialization construction uses the total Materialization Cost static property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/ReplacementMaterialization.lean#L606-L609
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/ReplacementMaterialization.lean#L606-L609

import Definitions.hex_1a.hex_a3.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_FiniteExperimentCost
import Definitions.hex_51.hex_9c.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentGeometry
import Definitions.hex_76.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_ReplacementMaterialization
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26ReplacementMaterialization
open Classical MeasureTheory
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26ReplacementEmbedding
open BDL26RXLocalReplacement BDL26RandomPerturbation BDL26FiniteEmbeddingExperiment
open BDL26RandomPhysicalLocality BDL26BoundedValence BDL26TannerLocalRegularity
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open scoped ENNReal BigOperators

theorem QEC.Coding.BDL26ReplacementMaterialization.totalMaterializationCost_static {L : ℝ} (p : GeometricParameters L) (N : ℕ)
    (z : Experiment p N) :
    totalMaterializationCost p N z = ∑ i : Fin N, materializationLabelCost p i.val := by sorry

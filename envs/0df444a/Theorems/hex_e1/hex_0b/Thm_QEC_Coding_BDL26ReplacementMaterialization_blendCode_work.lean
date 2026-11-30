-- Prove2me | Theorems.hex_e1.hex_0b.Thm_QEC_Coding_BDL26ReplacementMaterialization_blendCode_work
-- name    : QEC.Coding.BDL26ReplacementMaterialization.blendCode_work
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T03:07:43.096246+00:00
-- url     : https://prove2.me/theorems/e10b8a45-9ecd-4c10-b9cb-6b3e232887fe
-- title:
--   BDL26 Replacement Materialization: blend Code work
-- statement:
--   The BDL26 Replacement Materialization construction uses the blend Code work property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/ReplacementMaterialization.lean#L176-L178
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/ReplacementMaterialization.lean#L176-L178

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

theorem QEC.Coding.BDL26ReplacementMaterialization.blendCode_work {A : Type*} (t : RealExpr) (a b : PointCode A) :
    (blendCode t a b).work = 4*t.cost+a.work+b.work+16 := by sorry

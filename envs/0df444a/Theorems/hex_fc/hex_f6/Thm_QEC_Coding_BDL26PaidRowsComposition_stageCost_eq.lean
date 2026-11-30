-- Prove2me | Theorems.hex_fc.hex_f6.Thm_QEC_Coding_BDL26PaidRowsComposition_stageCost_eq
-- name    : QEC.Coding.BDL26PaidRowsComposition.stageCost_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T03:29:04.851393+00:00
-- url     : https://prove2.me/theorems/fcf61115-d995-4497-87d0-1077c7b3f030
-- title:
--   BDL26 Paid Rows Composition: stage Cost eq
-- statement:
--   The BDL26 Paid Rows Composition construction uses the stage Cost eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/PaidRowsComposition.lean#L172-L177
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/PaidRowsComposition.lean#L172-L177

import Definitions.hex_76.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_ReplacementMaterialization
import Definitions.hex_77.hex_42.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_IncomingRowsExecution
import Definitions.hex_78.hex_5f.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentCost
import Definitions.hex_37.hex_eb.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_PaidRowsComposition
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26PaidRowsComposition
open Classical MeasureTheory
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26ReplacementEmbedding
open BDL26RandomPerturbation BDL26FiniteEmbeddingExperiment
open BDL26ReplacementMaterialization BDL26IncomingRowsExecution
open BDL26RandomPhysicalLocality
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open scoped ENNReal BigOperators

theorem QEC.Coding.BDL26PaidRowsComposition.stageCost_eq {L : ℝ} (p : GeometricParameters L) (N : ℕ) (i : Fin N) (z : Experiment p N) :
    stageCost p N i z = rowStageCost p N i z+
      ((stageMaterializationCost p N i z+
        3*Fintype.card (Vertex (StagePresentation p (i.val+1))) : ℕ) : ℝ≥0∞) := by sorry

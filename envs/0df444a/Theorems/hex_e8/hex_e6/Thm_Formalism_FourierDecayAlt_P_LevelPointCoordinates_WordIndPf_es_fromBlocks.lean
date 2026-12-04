-- Prove2me | Theorems.hex_e8.hex_e6.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_es_fromBlocks
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.es_fromBlocks
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:38:56.388537+00:00
-- url     : https://prove2.me/theorems/e8e6afb5-0988-5ef6-a982-beb3df4b668f
-- title:
--   Word Ind Pf: es from Blocks
-- statement:
--   The Word Ind Pf construction uses the es from Blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordInductionOfPartsHolds.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordInductionOfPartsHolds.lean#L58-L65

import Definitions.hex_e4.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_BasePointSmoothAndMem
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_f9.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_WordInductionOfPartsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff ComplexConjugate Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.es_fromBlocks {l m n o : Type} {A : P → Matrix n l ℂ} {B' : P → Matrix n m ℂ} {C : P → Matrix o l ℂ}
    {D' : P → Matrix o m ℂ} (hA : ES A s) (hB : ES B' s) (hC : ES C s) (hD : ES D' s) :
    ES (fun x => Matrix.fromBlocks (A x) (B' x) (C x) (D' x)) s := by sorry

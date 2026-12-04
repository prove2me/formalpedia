-- Prove2me | Theorems.hex_f1.hex_9d.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_bumpG_eq_one
-- name    : Formalism.FourierDecayAlt.P.LeftFubiniLemmas.bumpG_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:43:28.769027+00:00
-- url     : https://prove2.me/theorems/f19d0efd-4d8c-5993-90dc-d247206b14b5
-- title:
--   Left Fubini Lemmas: bump G eq one
-- statement:
--   The Left Fubini Lemmas construction uses the bump G eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffBumpG.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffBumpG.lean#L49-L54

import Definitions.hex_9b.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaXiSplit
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
import Definitions.hex_33.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSizesOfHypotheses
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_bf.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffBumpG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.LeftFubiniLemmas.bumpG_eq_one {R : ℝ} {y : B.Mat k ρ} (hy : B.gN y ≤ R) : bumpG R y = 1 := by sorry

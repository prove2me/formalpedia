-- Prove2me | Theorems.hex_fa.hex_d7.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_norm_psi
-- name    : Formalism.FourierDecayAlt.P.LeftFubiniLemmas.norm_psi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:55:52.125977+00:00
-- url     : https://prove2.me/theorems/fad78332-0682-5c51-9c21-990ae508bf60
-- title:
--   Left Fubini Lemmas: norm psi
-- statement:
--   The Left Fubini Lemmas construction uses the norm psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffBumpG.lean#L105-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffBumpG.lean#L105-L108

import Definitions.hex_9b.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaXiSplit
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
import Definitions.hex_33.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSizesOfHypotheses
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_bf.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffBumpG
import Theorems.hex_e9.hex_cf.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Lim_norm_psi
import Theorems.hex_dc.hex_7b.Thm_Formalism_FourierDecayAlt_P_MeanNormSquaredBound_norm_psi
import Theorems.hex_e2.hex_e3.Thm_Formalism_FourierDecayAlt_P_SmoothnessOnGoodSet_norm_psi
import Theorems.hex_5e.hex_50.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_norm_psi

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
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.LeftFubiniLemmas.norm_psi (z : Fin (2 * ρ + k + 1) → ℂ) (c : ℂ) (g : B.Mat k ρ) : ‖psi k ρ z c g‖ = 1 := by sorry

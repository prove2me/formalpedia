-- Prove2me | Theorems.hex_f6.hex_4f.Thm_P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_continuous_xi__d423a3ea5352
-- name    : P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_continuous_xi__d423a3ea5352
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:05:49.240635+00:00
-- url     : https://prove2.me/theorems/f64f47ba-ad71-50ae-87c5-3af2409ab493
-- title:
--   P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas continuous xi  d423a3ea5352: P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas continuous xi  d423a3ea5352
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas continuous xi  d423a3ea5352 construction uses the P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas continuous xi  d423a3ea5352 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AestronglyMeasurableGermIntegrand.lean#L212-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AestronglyMeasurableGermIntegrand.lean#L212-L215

import Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
import Definitions.hex_7b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddedGroupMeasurePreserving
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_3a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AestronglyMeasurableGermIntegrand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_continuous_xi__d423a3ea5352 (Bs : B.RealPlaceData k ρ Wp Wq) : Continuous (fun P : B.SS k ρ => JF.xiP Bs P) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«LeftFubiniLemmas».«continuous_xi₂» := P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_continuous_xi__d423a3ea5352

-- Prove2me | Theorems.hex_e3.hex_fe.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_of_hinvM
-- name    : Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.of_hinvM
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T10:24:27.759679+00:00
-- url     : https://prove2.me/theorems/e3febc8f-e6b6-4206-a6ec-cdb1d6798d3e
-- title:
--   Smooth Extension Closed Set: of hinv M
-- statement:
--   The Smooth Extension Closed Set construction uses the of hinv M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AutomorphicInSphericalLevel.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AutomorphicInSphericalLevel.lean#L31-L37

import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
import Definitions.hex_7e.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsSmoothExt
import Definitions.hex_92.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundX
import Definitions.hex_3d.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AutomorphicInSphericalLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Set Filter Topology Metric PI.PolynomialProperness
noncomputable section
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.of_hinvM {A : Mt k r} (hA : Matrix.of A ∈ B.GV k r) : Matrix.of (hinvM A) = (Matrix.of A)⁻¹ := by sorry

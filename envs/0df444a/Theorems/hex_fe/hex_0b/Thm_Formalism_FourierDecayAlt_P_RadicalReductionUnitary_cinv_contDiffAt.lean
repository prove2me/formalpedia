-- Prove2me | Theorems.hex_fe.hex_0b.Thm_Formalism_FourierDecayAlt_P_RadicalReductionUnitary_cinv_contDiffAt
-- name    : Formalism.FourierDecayAlt.P.RadicalReductionUnitary.cinv_contDiffAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:49:00.605317+00:00
-- url     : https://prove2.me/theorems/fe0bae3e-cb9d-500f-a956-01373fa72422
-- title:
--   Radical Reduction Unitary: cinv cont Diff At
-- statement:
--   The Radical Reduction Unitary construction uses the cinv cont Diff At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalReductionUnitary.lean#L47-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalReductionUnitary.lean#L47-L56

import Definitions.hex_0e.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedL
import Definitions.hex_e4.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalReductionUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.RadicalReductionUnitary
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD Formalism.FourierDecayAlt.P.NFRadRedL
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.RadicalReductionUnitary.cinv_contDiffAt {g : Q.Mx k r} (hu : IsUnit (g + 1)) : ContDiffAt ℝ ∞ cinv g := by sorry

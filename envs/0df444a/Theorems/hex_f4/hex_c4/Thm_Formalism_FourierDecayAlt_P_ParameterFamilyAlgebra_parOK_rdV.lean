-- Prove2me | Theorems.hex_f4.hex_c4.Thm_Formalism_FourierDecayAlt_P_ParameterFamilyAlgebra_parOK_rdV
-- name    : Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra.parOK_rdV
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:48:39.276834+00:00
-- url     : https://prove2.me/theorems/f4c437b6-539f-5d57-a42c-3e62c36e414d
-- title:
--   Parameter Family Algebra: par OK rd V
-- statement:
--   The Parameter Family Algebra construction uses the par OK rd V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HasDerivAtRightDerivativeCurve.lean#L112-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HasDerivAtRightDerivativeCurve.lean#L112-L180

import Definitions.hex_ff.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothGConst
import Definitions.hex_f7.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasDerivAtRightDerivativeCurve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra.parOK_rdV {k ρ : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Q.Mx k ρ}
    (hX : Formalism.FourierDecayAlt.P.Qx3.LieLev (Fin.last ρ) X) : ParOK k ρ (E := E) (RdV X) := by sorry

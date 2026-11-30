-- Prove2me | Theorems.hex_df.hex_c5.Thm_P2M_Formalism_FourierDecayAlt_P_Qx7_ev_shS__5785fb974476
-- name    : P2M_Formalism_FourierDecayAlt_P_Qx7_ev_shS__5785fb974476
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:30:08.266796+00:00
-- url     : https://prove2.me/theorems/dfc5655d-2cb8-42c8-abc9-b36f455a57aa
-- title:
--   P2 M Formalism Fourier Decay Alt P Qx7 ev sh S  5785fb974476: P2 M Formalism Fourier Decay Alt P Qx7 ev sh S  5785fb974476
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Qx7 ev sh S  5785fb974476 construction uses the P2 M Formalism Fourier Decay Alt P Qx7 ev sh S  5785fb974476 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RttUpperRelationsFromDescent.lean#L420-L429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RttUpperRelationsFromDescent.lean#L420-L429

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_31.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RttUpperRelationsFromDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx7
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (β : ℂ) (n : ℤ) (l : Fin r)
variable {β n l}

theorem P2M_Formalism_FourierDecayAlt_P_Qx7_ev_shS__5785fb974476 (L : List (Term k r E)) (c : Fin r → ℂ) (g : Mx k r) :
    ev β n l (shS' L) c g = (star (c l))⁻¹ • ev β n l L c g := by sorry

alias «Formalism».«FourierDecayAlt».«P».«Qx7».«ev_shS'» := P2M_Formalism_FourierDecayAlt_P_Qx7_ev_shS__5785fb974476

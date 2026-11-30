-- Prove2me | Theorems.hex_f0.hex_cf.Thm_Formalism_FourierDecayAlt_P_CompactCoefficientAppend_cast_diag_apply
-- name    : Formalism.FourierDecayAlt.P.CompactCoefficientAppend.cast_diag_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:25:16.992978+00:00
-- url     : https://prove2.me/theorems/f0cf000e-6631-53e6-9bd2-4a3bad5e6360
-- title:
--   Compact Coefficient Append: cast diag apply
-- statement:
--   The Compact Coefficient Append construction uses the cast diag apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CptCoefContSupp.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CptCoefContSupp.lean#L27-L29

import Definitions.hex_4a.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormAnisotropicPart
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_db.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CptCoefContSupp
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CompactCoefficientAppend

theorem Formalism.FourierDecayAlt.P.CompactCoefficientAppend.cast_diag_apply {m n : ℕ} (e : m = n) (d : Fin m → ℂ) (x : Fin n) :
    (e ▸ d) x = d (Fin.cast e.symm x) := by sorry

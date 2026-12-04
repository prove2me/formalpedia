-- Prove2me | Theorems.hex_f3.hex_4b.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_eI_ne_esI
-- name    : Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.eI_ne_esI
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:14:45.277605+00:00
-- url     : https://prove2.me/theorems/f34b51aa-d166-5d71-8723-39cfaae56ac4
-- title:
--   Single Entry Hermitian Products: e I ne es I
-- statement:
--   The Single Entry Hermitian Products construction uses the e I ne es I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HpkMulSingleEsI.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HpkMulSingleEsI.lean#L49-L51

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_60.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HpkMulSingleEsI
import Theorems.hex_5e.hex_81.Thm_Formalism_FourierDecayAlt_P_Qx4_eI_ne_esI
import Theorems.hex_10.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx7_eI_ne_esI
import Theorems.hex_f3.hex_55.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_eI_ne_esI
import Theorems.hex_61.hex_b2.Thm_PI_IsotropicReflections_eI_ne_esI
import Theorems.hex_cc.hex_08.Thm_PI_QnWCellW_eI_ne_esI
import Theorems.hex_3e.hex_16.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_eI_ne_esI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.eI_ne_esI (b c : Fin r) : eI k r b ≠ esI k r c := by sorry

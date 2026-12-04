-- Prove2me | Theorems.hex_e0.hex_1c.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_herm_sum_right
-- name    : Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.herm_sum_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:43:14.130681+00:00
-- url     : https://prove2.me/theorems/e01c2962-f49a-5a8f-b36b-c45f842f8462
-- title:
--   Sym: herm sum right
-- statement:
--   The Sym construction uses the herm sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermSumRight.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermSumRight.lean#L22-L25

import Definitions.hex_57.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymbolW
import Definitions.hex_ce.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermSumRight
import Theorems.hex_da.hex_7c.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_sum_right
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_f1.hex_6f.Thm_PI_PolynomialProperness_CoreW_herm_sum_right
import Theorems.hex_04.hex_f6.Thm_PI_PolynomialProperness_herm_sum_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JfS Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
noncomputable section
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.herm_sum_right {ι : Type*} (s : Finset ι) (f : ι → Fin (2 * r + k + 1) → ℂ) (x : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) x (∑ j ∈ s, f j) = ∑ j ∈ s, herm (Hpk k r) x (f j) := by sorry

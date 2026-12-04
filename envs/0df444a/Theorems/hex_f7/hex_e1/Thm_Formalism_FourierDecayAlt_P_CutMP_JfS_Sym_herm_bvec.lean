-- Prove2me | Theorems.hex_f7.hex_e1.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_herm_bvec
-- name    : Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.herm_bvec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:26:24.728543+00:00
-- url     : https://prove2.me/theorems/f7e16de5-a549-507e-b30b-38239f22e9e9
-- title:
--   Sym: herm bvec
-- statement:
--   The Sym construction uses the herm bvec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermZeroOfTrace.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermZeroOfTrace.lean#L25-L30

import Definitions.hex_cf.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermZeroRight
import Definitions.hex_40.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermZeroOfTrace
import Theorems.hex_8d.hex_18.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_bvec
import Theorems.hex_2c.hex_e0.Thm_Formalism_FourierDecayAlt_P_B2x9_S1_herm_bvec
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_be.hex_87.Thm_Formalism_QuantumDeterminants_GBasic_herm_bvec
import Theorems.hex_56.hex_58.Thm_PI_IsotropicReflections_herm_bvec
import Theorems.hex_38.hex_7f.Thm_PI_StabPairsW_herm_bvec
import Theorems.hex_81.hex_68.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_RankOneLeviIdentities_herm_bvec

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

theorem Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.herm_bvec (x : Fin (2 * r + k + 1) → ℂ) (i : Fin (2 * r + k + 1)) :
    herm (Hpk k r) x (bvec i) = (Hpk k r *ᵥ x) i := by sorry

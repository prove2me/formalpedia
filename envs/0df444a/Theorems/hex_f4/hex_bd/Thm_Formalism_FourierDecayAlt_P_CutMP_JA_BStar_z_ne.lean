-- Prove2me | Theorems.hex_f4.hex_bd.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_z_ne
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.BStar.z_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T18:10:44.161615+00:00
-- url     : https://prove2.me/theorems/f4bd7292-bc6b-568e-9369-d901cf3fb39f
-- title:
--   BStar: z ne
-- statement:
--   The BStar construction uses the z ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L300-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L300-L301

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_72.hex_0c.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_z_ne
import Theorems.hex_66.hex_8e.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_z_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx2.Adj Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable (P : M.Par)
variable {P}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.BStar.z_ne (hTT : 0 ≤ P.TT) (q : Qp P.r P.TT) : q.1.2 ≠ 0 := by sorry

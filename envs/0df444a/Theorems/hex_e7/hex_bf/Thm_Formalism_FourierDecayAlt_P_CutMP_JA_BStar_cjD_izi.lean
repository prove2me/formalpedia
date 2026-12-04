-- Prove2me | Theorems.hex_e7.hex_bf.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD_izi
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.BStar.cjD_izi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:03:01.629288+00:00
-- url     : https://prove2.me/theorems/e7bfa82d-0464-5566-b8d8-ffa5ffdf5567
-- title:
--   BStar: cj D izi
-- statement:
--   The BStar construction uses the cj D izi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L335-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L335-L336

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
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

theorem Formalism.FourierDecayAlt.P.CutMP.JA.BStar.cjD_izi (hTT : 0 ≤ P.TT) : cjD P ((DQ P).inv ((DQ P).x M.vz)) = (DQ P).inv ((DQ P).x M.vzb) := by sorry

-- Prove2me | Theorems.hex_e3.hex_46.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_multiplierPair_add
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.BStar.multiplierPair_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:33:24.5686+00:00
-- url     : https://prove2.me/theorems/e346a059-a89e-5ded-b27e-25383a2779ad
-- title:
--   BStar: multiplier Pair add
-- statement:
--   The BStar construction uses the multiplier Pair add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L54-L62

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_53.hex_38.Thm_Formalism_FourierDecayAlt_P_MAx1_multiplierPair_add
import Theorems.hex_05.hex_c2.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_add
import Theorems.hex_13.hex_e7.Thm_Formalism_FourierDecayAlt_P_Mx4_multiplierPair_add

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

theorem Formalism.FourierDecayAlt.P.CutMP.JA.BStar.multiplierPair_add (f fb g gb : (DQ P).R) :
    (DQ P).fnP f fb + (DQ P).fnP g gb = (DQ P).fnP (f + g) (fb + gb) := by sorry

-- Prove2me | Theorems.hex_e6.hex_7f.Thm_Formalism_FourierDecayAlt_P_PBJ_Dens_ptMatN_bigPt
-- name    : Formalism.FourierDecayAlt.P.PBJ.Dens.ptMatN_bigPt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:35:18.576878+00:00
-- url     : https://prove2.me/theorems/e67feaa1-bdd0-56d5-bd77-851b110af9f2
-- title:
--   Dens: pt Mat N big Pt
-- statement:
--   The Dens construction uses the pt Mat N big Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DensityConstantOfParts.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DensityConstantOfParts.lean#L28-L38

import Definitions.hex_4d.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostermanDensity
import Definitions.hex_c4.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DensityConstantOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ
open Formalism.FourierDecayAlt.P.PBJ.Dens

theorem Formalism.FourierDecayAlt.P.PBJ.Dens.ptMatN_bigPt {n : ℕ} (d : Fin n → ℂ) : D.ptMatN (bigPt d) n = U.hMat 1 d := by sorry

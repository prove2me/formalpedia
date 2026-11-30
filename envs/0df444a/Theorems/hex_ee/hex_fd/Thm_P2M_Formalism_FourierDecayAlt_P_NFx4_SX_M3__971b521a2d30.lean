-- Prove2me | Theorems.hex_ee.hex_fd.Thm_P2M_Formalism_FourierDecayAlt_P_NFx4_SX_M3__971b521a2d30
-- name    : P2M_Formalism_FourierDecayAlt_P_NFx4_SX_M3__971b521a2d30
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:57:26.481459+00:00
-- url     : https://prove2.me/theorems/eefd2cfe-6dd2-5ae7-acc4-90b993f46f5c
-- title:
--   P2 M Formalism Fourier Decay Alt P NFx4 SX M3  971b521a2d30: P2 M Formalism Fourier Decay Alt P NFx4 SX M3  971b521a2d30
-- statement:
--   The P2 M Formalism Fourier Decay Alt P NFx4 SX M3  971b521a2d30 construction uses the P2 M Formalism Fourier Decay Alt P NFx4 SX M3  971b521a2d30 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2501-L2501
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2501-L2501

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : R.LevelData A r)

theorem P2M_Formalism_FourierDecayAlt_P_NFx4_SX_M3__971b521a2d30 : L.GG * (L.nabs * (L.GG * (L.ζb * L.GGi))) = L.GG * (L.nabs * L.ζb) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«NFx4».«SX».«M3'» := P2M_Formalism_FourierDecayAlt_P_NFx4_SX_M3__971b521a2d30

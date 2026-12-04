-- Prove2me | Theorems.hex_fb.hex_0c.Thm_P2M_Formalism_L2_SG_Pf_PCount_det_map__a3e235f241c4
-- name    : P2M_Formalism_L2_SG_Pf_PCount_det_map__a3e235f241c4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:04:51.096958+00:00
-- url     : https://prove2.me/theorems/fb0c3b9f-bc33-5013-8be2-24a79c51fff5
-- title:
--   P2 M Formalism L2 SG Pf PCount det map  a3e235f241c4: P2 M Formalism L2 SG Pf PCount det map  a3e235f241c4
-- statement:
--   The P2 M Formalism L2 SG Pf PCount det map  a3e235f241c4 construction uses the P2 M Formalism L2 SG Pf PCount det map  a3e235f241c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LeadMAddCorner.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LeadMAddCorner.lean#L13-L14

import Definitions.hex_e2.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOfSteps
import Definitions.hex_ae.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadMAddCorner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open Formalism.MainNotions.S Formalism.L2.SG.Pf.AtPt
variable {K K' : Type*} [CommRing K] [CommRing K']

theorem P2M_Formalism_L2_SG_Pf_PCount_det_map__a3e235f241c4 {m : ℕ} (f : K →+* K') (A : Matrix (Fin m) (Fin m) K) : (A.map f).det = f A.det := by sorry

alias «Formalism».«L2».«SG».«Pf».«PCount».«det_map'» := P2M_Formalism_L2_SG_Pf_PCount_det_map__a3e235f241c4

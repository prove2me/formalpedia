-- Prove2me | Theorems.hex_e0.hex_3e.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_det_eq_Dl
-- name    : Formalism.L2.SG.NGCut.NormalVectorPairings.det_eq_Dl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:56:20.090967+00:00
-- url     : https://prove2.me/theorems/e03e6419-34d9-480d-8cf7-155871d04de0
-- title:
--   Normal Vector Pairings: det eq Dl
-- statement:
--   The Normal Vector Pairings construction uses the det eq Dl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PairingOmegaPrimeZ.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PairingOmegaPrimeZ.lean#L75-L78

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_9e.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PairingOmegaPrimeZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
open Formalism.MainNotions.S Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
variable (F : FlagG S r T) (F' : FlagG S r T')

theorem Formalism.L2.SG.NGCut.NormalVectorPairings.det_eq_Dl : (Zhat F F').det = Dl F F' (r + 1) := by sorry

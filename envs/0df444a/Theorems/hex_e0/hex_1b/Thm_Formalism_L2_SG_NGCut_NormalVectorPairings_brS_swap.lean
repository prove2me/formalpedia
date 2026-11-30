-- Prove2me | Theorems.hex_e0.hex_1b.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_brS_swap
-- name    : Formalism.L2.SG.NGCut.NormalVectorPairings.brS_swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:31:38.489801+00:00
-- url     : https://prove2.me/theorems/e01bd6c3-5ad3-42a8-b30f-6885d1028daf
-- title:
--   Normal Vector Pairings: br S swap
-- statement:
--   The Normal Vector Pairings construction uses the br S swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PairingOmegaPrimeZ.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PairingOmegaPrimeZ.lean#L38-L39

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

theorem Formalism.L2.SG.NGCut.NormalVectorPairings.brS_swap (x y : S.V) : brS S y x = star (brS S x y) := by sorry

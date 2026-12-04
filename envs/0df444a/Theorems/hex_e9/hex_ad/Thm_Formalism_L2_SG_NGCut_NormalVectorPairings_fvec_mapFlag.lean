-- Prove2me | Theorems.hex_e9.hex_ad.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_fvec_mapFlag
-- name    : Formalism.L2.SG.NGCut.NormalVectorPairings.fvec_mapFlag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:49:51.213576+00:00
-- url     : https://prove2.me/theorems/e9ad6198-41ae-5dcd-8efc-41bf36b06334
-- title:
--   Normal Vector Pairings: fvec map Flag
-- statement:
--   The Normal Vector Pairings construction uses the fvec map Flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FvecMapFlag.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FvecMapFlag.lean#L27-L32

import Mathlib
import Definitions.hex_52.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SymmMemOfMem
import Definitions.hex_61.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FvecMapFlag
import Theorems.hex_f4.hex_16.Thm_Formalism_L2_SG_Pf_fvec_mapFlag
import Theorems.hex_47.hex_a3.Thm_Formalism_L2_SG_Saturated_fvec_mapFlag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Module Matrix
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem Formalism.L2.SG.NGCut.NormalVectorPairings.fvec_mapFlag (g : S.V ≃ₗ[E] S.V) (hg : g ∈ Formalism.HermitianLatticesTheory.isom S.hT) (F : FlagG S r T) (b : Fin (r + 1)) :
    (mapFlag g hg F).fvec b = g (F.fvec b) := by sorry

-- Prove2me | Theorems.hex_df.hex_b4.Thm_Formalism_L2_SG_Pf_TupOrb_zhat_move
-- name    : Formalism.L2.SG.Pf.TupOrb.zhat_move
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:11:07.911946+00:00
-- url     : https://prove2.me/theorems/dfb43f9d-9efc-51a4-8aeb-b3abb2199afe
-- title:
--   Tup Orb: zhat move
-- statement:
--   The Tup Orb construction uses the zhat move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupOrb.lean#L115-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupOrb.lean#L115-L152

import Mathlib
import Definitions.hex_71.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RepAtTup
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_04.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOrb
import Theorems.hex_21.hex_4d.Thm_Formalism_L2_SG_Pf_zhat_move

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupOrb
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem Formalism.L2.SG.Pf.TupOrb.zhat_move {Λ : Submodule (𝓞 E) S.V} {T : E} (F : LFlag S r T) {n : S.V ≃ₗ[E] S.V} (hn : n ∈ NLam Λ F)
    (β : Matrix (Fin (r + 1)) (Fin (r + 1)) E) {f f' : Fin (r + 1) → S.V}
    (h : ∀ e d, S.hT (frame F e) (f d) = S.hT (frame F e) (f' d)) (a b : Fin (r + 1)) :
    S.hT (frame F a) (n (rAct β f b)) = S.hT (frame F a) (n (rAct β f' b)) := by sorry

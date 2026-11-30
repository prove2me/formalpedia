-- Prove2me | Theorems.hex_eb.hex_f4.Thm_P2M_Formalism_L2_SG_Pf_PCount_BI_F__surjective_db7dce2c07cd
-- name    : P2M_Formalism_L2_SG_Pf_PCount_BI_F__surjective_db7dce2c07cd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:33:15.879428+00:00
-- url     : https://prove2.me/theorems/ebf433a4-82b4-403f-a32a-4bd2f9a012af
-- title:
--   P2 M Formalism L2 SG Pf PCount BI F  surjective db7dce2c07cd: P2 M Formalism L2 SG Pf PCount BI F  surjective db7dce2c07cd
-- statement:
--   The P2 M Formalism L2 SG Pf PCount BI F  surjective db7dce2c07cd construction uses the P2 M Formalism L2 SG Pf PCount BI F  surjective db7dce2c07cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PcBridgeA.lean#L278-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PcBridgeA.lean#L278-L347

import Mathlib
import Definitions.hex_a6.hex_58.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcBridgeA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.PCount.BI
open Submodule
variable {E : Type} [CommRing E] (R : Subring E)
variable {R}
variable {C₁ C₂ : Type} [AddCommGroup C₁] [Module R C₁] [AddCommGroup C₂] [Module R C₂]
  {α₁ : C₁ →ₗ[R] Qt R} {α₂ : C₂ →ₗ[R] Qt R} {β₁ : C₁} {β₂ : C₂} {u : E} (hu : IsUnit u)
  (hb₁ : α₁ β₁ + (Rs R).mkQ u = 0) (hb₂ : α₂ β₂ + (Rs R).mkQ u = 0)

theorem P2M_Formalism_L2_SG_Pf_PCount_BI_F__surjective_db7dce2c07cd : Function.Surjective (Fψ hu hb₁ hb₂) := by sorry

alias «Formalism».«L2».«SG».«Pf».«PCount».«BI».«Fψ_surjective» := P2M_Formalism_L2_SG_Pf_PCount_BI_F__surjective_db7dce2c07cd

-- Prove2me | Theorems.hex_f6.hex_28.Thm_PI_LocCntLat_GC_sharp_le_span_dual
-- name    : PI.LocCntLat.GC.sharp_le_span_dual
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:43:15.904566+00:00
-- url     : https://prove2.me/theorems/f628fbbb-7e2a-50fa-a575-6a3a867ef3e2
-- title:
--   GC: sharp le span dual
-- statement:
--   The GC construction uses the sharp le span dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SharpDualSpans/GlueConvA.lean#L110-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SharpDualSpans/GlueConvA.lean#L110-L141

import Definitions.hex_88.hex_2d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueEtaPf
import Definitions.hex_52.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueConvA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Matrix
open PI PI.LocCntLat PI.LocCntLat.GC
open PI.LocCntLat.GE
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]

theorem PI.LocCntLat.GC.sharp_le_span_dual (H : HermSp M V) {r : ℕ} (t : Term V M r) (hG : IsUnit (H.gram (H.MMfam t)).det)
    (u : Fin (r + 1) ⊕ Fin (r + 1) → V) (hu : ∀ j, u j ∈ Submodule.span E (Set.range (H.MMfam t)))
    (hu' : ∀ j i, H.h (u j) (H.MMfam t i) = if i = j then 1 else 0) :
    (MMsharp H t : Set V) ⊆ Submodule.span M.L.O (Set.range u) := by sorry

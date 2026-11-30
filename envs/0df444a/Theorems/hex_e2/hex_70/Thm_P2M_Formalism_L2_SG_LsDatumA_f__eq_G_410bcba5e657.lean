-- Prove2me | Theorems.hex_e2.hex_70.Thm_P2M_Formalism_L2_SG_LsDatumA_f__eq_G_410bcba5e657
-- name    : P2M_Formalism_L2_SG_LsDatumA_f__eq_G_410bcba5e657
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:29:25.237661+00:00
-- url     : https://prove2.me/theorems/e270c675-ab10-54fd-b1be-94d2471fb713
-- title:
--   P2 M Formalism L2 SG Ls Datum A f  eq G 410bcba5e657: P2 M Formalism L2 SG Ls Datum A f  eq G 410bcba5e657
-- statement:
--   The P2 M Formalism L2 SG Ls Datum A f  eq G 410bcba5e657 construction uses the P2 M Formalism L2 SG Ls Datum A f  eq G 410bcba5e657 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/GramMMUnitOfTerm.lean#L128-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/GramMMUnitOfTerm.lean#L128-L131

import Mathlib
import Definitions.hex_8b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_XLeSpanRight
import Definitions.hex_86.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ExistsOfMemSmulLat
import Definitions.hex_a3.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumATools
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_b2.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GramMMUnitOfTerm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumA
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) {r : ℕ}

theorem P2M_Formalism_L2_SG_LsDatumA_f__eq_G_410bcba5e657 (g : SplitG M.L) (hs : M.split = some g) (t : Term V M r) (a : Fin (r + 1)) :
    t.f' a = t.f a + algebraMap F E (g.q : F) • H.MMfam t (Sum.inr a) := by sorry

alias «Formalism».«L2».«SG».«LsDatumA».«f'_eq_G» := P2M_Formalism_L2_SG_LsDatumA_f__eq_G_410bcba5e657

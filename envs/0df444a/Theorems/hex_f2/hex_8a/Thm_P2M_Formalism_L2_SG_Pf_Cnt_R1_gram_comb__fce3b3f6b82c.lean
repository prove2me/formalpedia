-- Prove2me | Theorems.hex_f2.hex_8a.Thm_P2M_Formalism_L2_SG_Pf_Cnt_R1_gram_comb__fce3b3f6b82c
-- name    : P2M_Formalism_L2_SG_Pf_Cnt_R1_gram_comb__fce3b3f6b82c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:18.106942+00:00
-- url     : https://prove2.me/theorems/f28a6f65-5e25-55d4-9367-1861e6e50355
-- title:
--   P2 M Formalism L2 SG Pf Cnt R1 gram comb  fce3b3f6b82c: P2 M Formalism L2 SG Pf Cnt R1 gram comb  fce3b3f6b82c
-- statement:
--   The P2 M Formalism L2 SG Pf Cnt R1 gram comb  fce3b3f6b82c construction uses the P2 M Formalism L2 SG Pf Cnt R1 gram comb  fce3b3f6b82c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/GramComb.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/GramComb.lean#L20-L28

import Definitions.hex_b1.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ExistsDualGen
import Definitions.hex_5a.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRDet
import Definitions.hex_85.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GramComb
import Theorems.hex_86.hex_13.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_conjTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.MainNotions.S Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R1
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}

theorem P2M_Formalism_L2_SG_Pf_Cnt_R1_gram_comb__fce3b3f6b82c {ι : Type} [Fintype ι] (p : ι → S.V) (A : Matrix ι ι E) (b c : ι) :
    S.hT (∑ a, A a b • p a) (∑ a, A a c • p a) =
      (A.conjTranspose * Matrix.of (fun a a' => S.hT (p a) (p a')) * A) b c := by sorry

alias «Formalism».«L2».«SG».«Pf».«Cnt».«R1».«gram_comb'» := P2M_Formalism_L2_SG_Pf_Cnt_R1_gram_comb__fce3b3f6b82c

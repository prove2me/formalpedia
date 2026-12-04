-- Prove2me | Theorems.hex_f5.hex_4a.Thm_P2M_Formalism_L2_SG_Pf_Cnt_R3_z__ne_e672ff225d70
-- name    : P2M_Formalism_L2_SG_Pf_Cnt_R3_z__ne_e672ff225d70
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:22.943455+00:00
-- url     : https://prove2.me/theorems/f54a387f-a19e-5085-9793-f375cec963a8
-- title:
--   P2 M Formalism L2 SG Pf Cnt R3 z  ne e672ff225d70: P2 M Formalism L2 SG Pf Cnt R3 z  ne e672ff225d70
-- statement:
--   The P2 M Formalism L2 SG Pf Cnt R3 z  ne e672ff225d70 construction uses the P2 M Formalism L2 SG Pf Cnt R3 z  ne e672ff225d70 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/CoeffOfSpan.lean#L195-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/CoeffOfSpan.lean#L195-L197

import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Definitions.hex_34.hex_77.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CoeffOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {T T' : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {F' : LFlag (VS D) D.R.rS T'}
variable (hw : LinearIndependent D.host.E (Sum.elim F0.fvec F'.fl.fvec))
include hw
variable {Λ : Submodule (𝓞 D.host.E) (VS D).V}
  (hB : Λ ⊓ (UPair D F0 F').restrictScalars (𝓞 D.host.E) = BB D F0 F')
include hB
omit hB

theorem P2M_Formalism_L2_SG_Pf_Cnt_R3_z__ne_e672ff225d70 : F'.fl.z ≠ 0 := by sorry

alias «Formalism».«L2».«SG».«Pf».«Cnt».«R3».«z'_ne» := P2M_Formalism_L2_SG_Pf_Cnt_R3_z__ne_e672ff225d70

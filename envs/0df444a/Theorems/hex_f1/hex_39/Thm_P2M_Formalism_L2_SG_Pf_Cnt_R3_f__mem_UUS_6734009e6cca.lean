-- Prove2me | Theorems.hex_f1.hex_39.Thm_P2M_Formalism_L2_SG_Pf_Cnt_R3_f__mem_UUS_6734009e6cca
-- name    : P2M_Formalism_L2_SG_Pf_Cnt_R3_f__mem_UUS_6734009e6cca
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:16.113094+00:00
-- url     : https://prove2.me/theorems/f139b932-f185-53b3-94eb-c918c6b71307
-- title:
--   P2 M Formalism L2 SG Pf Cnt R3 f  mem UUS 6734009e6cca: P2 M Formalism L2 SG Pf Cnt R3 f  mem UUS 6734009e6cca
-- statement:
--   The P2 M Formalism L2 SG Pf Cnt R3 f  mem UUS 6734009e6cca construction uses the P2 M Formalism L2 SG Pf Cnt R3 f  mem UUS 6734009e6cca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/IsAdmissibleIntegralBasisChangeOne.lean#L41-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/IsAdmissibleIntegralBasisChangeOne.lean#L41-L50

import Definitions.hex_34.hex_77.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CoeffOfSpan
import Definitions.hex_6d.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_IsAdmissibleIntegralBasisChangeOne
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
  {Λ : Submodule (𝓞 D.host.E) (VS D).V}

theorem P2M_Formalism_L2_SG_Pf_Cnt_R3_f__mem_UUS_6734009e6cca (i : Fin (D.R.rS + 1)) : F'.fl.fvec i ∈ UUS D F0 F' := by sorry

alias «Formalism».«L2».«SG».«Pf».«Cnt».«R3».«f'_mem_UUS» := P2M_Formalism_L2_SG_Pf_Cnt_R3_f__mem_UUS_6734009e6cca

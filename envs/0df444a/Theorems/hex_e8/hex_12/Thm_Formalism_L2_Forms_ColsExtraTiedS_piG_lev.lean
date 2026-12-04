-- Prove2me | Theorems.hex_e8.hex_12.Thm_Formalism_L2_Forms_ColsExtraTiedS_piG_lev
-- name    : Formalism.L2.Forms.ColsExtraTiedS.piG_lev
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:08:02.175732+00:00
-- url     : https://prove2.me/theorems/e81232e7-d8f0-52d8-91ad-e50470753326
-- title:
--   Cols Extra Tied S: pi G lev
-- statement:
--   The Cols Extra Tied S construction uses the pi G lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/ExtraSym.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/ExtraSym.lean#L23-L31

import Definitions.hex_74.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_BothSym
import Definitions.hex_b0.hex_ea.Def_Formalism_LocalToGlobal_HermitianColumns_FullSym
import Definitions.hex_a8.hex_44.Def_Formalism_LocalToGlobal_HermitianForms_ExtraSym
import Theorems.hex_53.hex_56.Thm_Formalism_L2_Herm_JoinTiedS_piG_lev
import Theorems.hex_11.hex_dd.Thm_Formalism_L2_Herm_JoinTied_piG_lev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.Forms

theorem Formalism.L2.Forms.ColsExtraTiedS.piG_lev {D : D7} {C : ColsTiedSym D} {Fu : ColsFullS C} {L : SizeData₂ D} {hT : GatTies D}
    {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {K : Formalism.MainNotions.G.Consts} {Y : DivX D} {cX : ExtraC}
    {ex : Extra D L hT Gi Gl K Y cX} (h : ColsExtraTiedS Fu ex) : PiGLevel D ex.lev ex.errX := by sorry

-- Prove2me | Theorems.hex_f9.hex_fc.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_fStarC_of_leaves__f047d97cf823
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_fStarC_of_leaves__f047d97cf823
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:26:54.793508+00:00
-- url     : https://prove2.me/theorems/f9fc23a9-7fdf-5e3e-bf87-a4f864a43b61
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar f Star C of leaves  f047d97cf823: P2 M Formalism L2 SG Pf Frame Global Patching FStar f Star C of leaves  f047d97cf823
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar f Star C of leaves  f047d97cf823 construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar f Star C of leaves  f047d97cf823 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBwdBetaF.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBwdBetaF.lean#L27-L32

import Mathlib
import Definitions.hex_13.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StarExists2OfGood
import Definitions.hex_a4.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmPartPf
import Definitions.hex_a9.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdN
import Definitions.hex_86.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FrGlobOfFstar
import Definitions.hex_a2.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BwdTermHolds
import Definitions.hex_f5.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaS
import Definitions.hex_e9.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaRep
import Definitions.hex_2f.hex_15.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaF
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_fStarC_of_leaves__f047d97cf823 (hC : CtxP u u' F0 what₂) (hLP : LprPart Zd u u' F0 what₂)
    (hRat : BetaRat Zd u u' F0 what₂) (hInt : BetaInt Zd u u' F0 what₂) : FStarC Zd u u' F0 what₂ := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«fStarC_of_leaves'» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_fStarC_of_leaves__f047d97cf823

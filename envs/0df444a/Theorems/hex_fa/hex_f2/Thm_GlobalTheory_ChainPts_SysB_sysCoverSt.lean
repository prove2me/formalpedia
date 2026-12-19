-- Prove2me | Theorems.hex_fa.hex_f2.Thm_GlobalTheory_ChainPts_SysB_sysCoverSt
-- name    : GlobalTheory.ChainPts.SysB.sysCoverSt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:25:59.518944+00:00
-- url     : https://prove2.me/theorems/faf2b4b0-bd90-58c8-be09-2aa62096197f
-- title:
--   Sys B: sys Cover St
-- statement:
--   The Sys B construction uses the sys Cover St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SystemCoverOfChains.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SystemCoverOfChains.lean#L23-L30

import Mathlib
import Definitions.hex_14.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyNoetherianBase
import Definitions.hex_f2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyRChainOfIsUnit
import Definitions.hex_79.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapPolBCBijective
import Definitions.hex_27.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BarSmulDualVec
import Definitions.hex_b9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdIffOfCompletion
import Definitions.hex_21.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapHodgeTate
import Definitions.hex_b9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearExtendPi
import Definitions.hex_b9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualFamily
import Definitions.hex_fd.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCombInt
import Definitions.hex_f7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalRoots
import Definitions.hex_61.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftBaseChangeDualBijective
import Definitions.hex_3e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOmegaMapTanForm
import Definitions.hex_e4.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackCompHomApp
import Definitions.hex_dc.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValFCrdResM
import Definitions.hex_80.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapEpsMulOne
import Definitions.hex_57.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualBasis
import Definitions.hex_c9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SystemCoverOfChains
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB

theorem GlobalTheory.ChainPts.SysB.sysCoverSt : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → GlobalTheory.Published.PrismaticDieudonnePerfd →
    GlobalTheory.GroupBplus.GroupAllSt → GlobalTheory.RingChain.ExistsSt → GlobalTheory.RingChain.MapSt → GlobalTheory.ChainPts.SysCoverSt := by sorry

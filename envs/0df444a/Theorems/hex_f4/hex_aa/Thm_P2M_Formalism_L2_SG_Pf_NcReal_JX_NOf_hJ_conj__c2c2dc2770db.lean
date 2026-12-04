-- Prove2me | Theorems.hex_f4.hex_aa.Thm_P2M_Formalism_L2_SG_Pf_NcReal_JX_NOf_hJ_conj__c2c2dc2770db
-- name    : P2M_Formalism_L2_SG_Pf_NcReal_JX_NOf_hJ_conj__c2c2dc2770db
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:18:27.234501+00:00
-- url     : https://prove2.me/theorems/f4aac32c-6ad4-5ae0-93e7-0df3cfe7b277
-- title:
--   P2 M Formalism L2 SG Pf Nc Real JX NOf h J conj  c2c2dc2770db: P2 M Formalism L2 SG Pf Nc Real JX NOf h J conj  c2c2dc2770db
-- statement:
--   The P2 M Formalism L2 SG Pf Nc Real JX NOf h J conj  c2c2dc2770db construction uses the P2 M Formalism L2 SG Pf Nc Real JX NOf h J conj  c2c2dc2770db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/RowVZero.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/RowVZero.lean#L24-L27

import Mathlib
import Definitions.hex_1e.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibCut
import Definitions.hex_dc.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FrameZZEqNegT
import Definitions.hex_17.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SpanAtMono
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_2e.hex_5f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_RowVZero
import Theorems.hex_71.hex_ac.Thm_P2M_Formalism_L2_SG_Pf_hJ_conj__1b0ad732291b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_L2_SG_Pf_NcReal_JX_NOf_hJ_conj__c2c2dc2770db {n : ℕ} (ε : Fin n → Bool) (x y : Fin n → ℂ) : hJ ε y x = star (hJ ε x y) := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcReal».«JX».«NOf».«hJ_conj'» := P2M_Formalism_L2_SG_Pf_NcReal_JX_NOf_hJ_conj__c2c2dc2770db

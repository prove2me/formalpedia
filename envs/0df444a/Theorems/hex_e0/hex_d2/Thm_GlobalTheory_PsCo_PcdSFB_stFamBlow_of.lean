-- Prove2me | Theorems.hex_e0.hex_d2.Thm_GlobalTheory_PsCo_PcdSFB_stFamBlow_of
-- name    : GlobalTheory.PsCo.PcdSFB.stFamBlow_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:11:53.36493+00:00
-- url     : https://prove2.me/theorems/e0d2a1f1-a8fc-5cf5-9d60-347fdadeee67
-- title:
--   Pcd SFB: st Fam Blow of
-- statement:
--   The Pcd SFB construction uses the st Fam Blow of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivScale.lean#L225-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivScale.lean#L225-L281

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_9c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc3
open scoped ContDiff
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcdSFB

theorem GlobalTheory.PsCo.PcdSFB.stFamBlow_of (hB : StBlow) : StFamBlow := by sorry

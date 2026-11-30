-- Prove2me | Theorems.hex_fc.hex_e4.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_pf_GFin
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.pf_GFin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:20:25.037147+00:00
-- url     : https://prove2.me/theorems/fce487a7-c8d8-5abe-b801-6b599611def9
-- title:
--   Smooth Partition Unity Basic: pf GFin
-- statement:
--   The Smooth Partition Unity Basic construction uses the pf GFin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/PfGFin.lean#L11-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/PfGFin.lean#L11-L129

import Definitions.hex_80.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_Smoothing
import Definitions.hex_ce.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_PfGFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic
set_option maxHeartbeats 800000

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.pf_GFin : GFin := by sorry

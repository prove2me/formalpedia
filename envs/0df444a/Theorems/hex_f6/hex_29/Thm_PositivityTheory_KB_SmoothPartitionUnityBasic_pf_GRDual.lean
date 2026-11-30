-- Prove2me | Theorems.hex_f6.hex_29.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_pf_GRDual
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.pf_GRDual
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:20:28.321881+00:00
-- url     : https://prove2.me/theorems/f6294a30-a0f7-5a67-ae0c-0fe7dbd4854e
-- title:
--   Smooth Partition Unity Basic: pf GRDual
-- statement:
--   The Smooth Partition Unity Basic construction uses the pf GRDual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/GRDual.lean#L120-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/GRDual.lean#L120-L270

import Definitions.hex_80.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_Smoothing
import Definitions.hex_0b.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_GRDual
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
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
attribute [local irreducible] lam ret term
set_option maxHeartbeats 600000

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.pf_GRDual : GRDual := by sorry

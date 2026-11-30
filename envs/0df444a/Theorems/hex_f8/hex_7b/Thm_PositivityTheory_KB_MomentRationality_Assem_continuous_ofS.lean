-- Prove2me | Theorems.hex_f8.hex_7b.Thm_PositivityTheory_KB_MomentRationality_Assem_continuous_ofS
-- name    : PositivityTheory.KB.MomentRationality.Assem.continuous_ofS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:20:25.130895+00:00
-- url     : https://prove2.me/theorems/f87be087-6975-5e54-bca5-4cdd83bb2729
-- title:
--   Assem: continuous of S
-- statement:
--   The Assem construction uses the continuous of S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/SetLIntegralPreimageMulLeft.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/SetLIntegralPreimageMulLeft.lean#L43-L49

import Definitions.hex_83.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_InstLCSL
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
import Definitions.hex_c7.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_SetLIntegralPreimageMulLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL GroundTheory.Automorphic
open scoped ENNReal Pointwise
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Assem
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
omit [NumberField L]

theorem PositivityTheory.KB.MomentRationality.Assem.continuous_ofS : Continuous (ofS L N) := by sorry

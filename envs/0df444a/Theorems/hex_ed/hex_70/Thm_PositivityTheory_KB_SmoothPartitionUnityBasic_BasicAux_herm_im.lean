-- Prove2me | Theorems.hex_ed.hex_70.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_BasicAux_herm_im
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux.herm_im
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:06.411705+00:00
-- url     : https://prove2.me/theorems/ed70b4c6-bcf5-43b6-b2ff-dce4b37b8a5c
-- title:
--   Basic Aux: herm im
-- statement:
--   The Basic Aux construction uses the herm im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/ReNonnegPsd.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/ReNonnegPsd.lean#L21-L25

import Mathlib
import Definitions.hex_1b.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_ReNonnegPsd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
set_option linter.unusedSectionVars false
variable {n : Type} [Fintype n] [DecidableEq n]

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux.herm_im (A : Matrix n n ℂ) (hA : A.IsHermitian) (a : n → ℂ) :
    (star a ⬝ᵥ (A *ᵥ a)).im = 0 := by sorry

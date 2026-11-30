-- Prove2me | Theorems.hex_e8.hex_e0.Thm_PositivityTheory_KB_SimplicialChains_cone_single
-- name    : PositivityTheory.KB.SimplicialChains.cone_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:20:37.324288+00:00
-- url     : https://prove2.me/theorems/e8e04adb-f3a1-4dd8-931e-3f5022b0e5b4
-- title:
--   Simplicial Chains: cone single
-- statement:
--   The Simplicial Chains construction uses the cone single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L33-L35

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SimplicialChains
variable {X Y Z : Type}

theorem PositivityTheory.KB.SimplicialChains.cone_single (a : X) (n : ℕ) (t : Fin n → X) (c : ℝ) :
    cone a n (Finsupp.single t c) = Finsupp.single (Fin.cons a t : Fin (n + 1) → X) c := by sorry

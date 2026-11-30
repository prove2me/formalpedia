-- Prove2me | Theorems.hex_fd.hex_12.Thm_GlobalTheory_LowestTypes_below_le_top
-- name    : GlobalTheory.LowestTypes.below_le_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:40:23.724129+00:00
-- url     : https://prove2.me/theorems/fd12e3bb-2920-5a5b-8085-ef70b1423498
-- title:
--   Lowest Types: below le top
-- statement:
--   The Lowest Types construction uses the below le top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L345-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L345-L350

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_b2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.LowestTypes

theorem GlobalTheory.LowestTypes.below_le_top {l : List ℚ} {θ v : ℚ} (hs : l.Pairwise (· > ·))
    (h : ∀ e ∈ l, θ ≤ e ∧ ∃ k : ℤ, e = θ + k) (hv : v ∈ l) : below l v ≤ v - θ := by sorry

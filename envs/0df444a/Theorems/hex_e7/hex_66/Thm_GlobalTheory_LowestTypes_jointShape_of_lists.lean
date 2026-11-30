-- Prove2me | Theorems.hex_e7.hex_66.Thm_GlobalTheory_LowestTypes_jointShape_of_lists
-- name    : GlobalTheory.LowestTypes.jointShape_of_lists
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:40:22.755067+00:00
-- url     : https://prove2.me/theorems/e766b29b-5719-5b10-b801-3a01a9bdf015
-- title:
--   Lowest Types: joint Shape of lists
-- statement:
--   The Lowest Types construction uses the joint Shape of lists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L267-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L267-L292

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

theorem GlobalTheory.LowestTypes.jointShape_of_lists {p q r s t : ℕ} {μ : Ix p q → ℚ} {μ' : Ix r s → ℚ}
    {la lb lc ld : List ℚ}
    (sa : la.Pairwise (· ≥ ·)) (sb : lb.Pairwise (· ≥ ·)) (sc : lc.Pairwise (· ≥ ·))
    (sd : ld.Pairwise (· ≥ ·))
    (ha : ∀ v ∈ la, 0 ≤ v ∧ ∃ k : ℤ, v = k) (hb : ∀ v ∈ lb, v ≤ 0 ∧ ∃ k : ℤ, v = k)
    (hc : ∀ v ∈ lc, 0 ≤ v ∧ ∃ k : ℤ, v = k) (hd : ∀ v ∈ ld, v ≤ 0 ∧ ∃ k : ℤ, v = k)
    (hp : p = la.length + lb.length) (hq : q = lc.length + ld.length)
    (hr : r = la.length + ld.length + t) (hs : s = lc.length + lb.length)
    (e : shiftNu (cPair r s) μ = ofBlocks (la ++ lb) (lc ++ ld))
    (e' : shiftNu (cPair p q) μ' = ofBlocks (la ++ List.replicate t 0 ++ ld) (lc ++ lb)) :
    JointShape p q r s μ μ' := by sorry

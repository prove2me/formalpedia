-- Prove2me | Theorems.hex_fd.hex_32.Thm_GlobalTheory_JointShapeUniq_filter_neg
-- name    : GlobalTheory.JointShapeUniq.filter_neg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:13:34.106263+00:00
-- url     : https://prove2.me/theorems/fd32ebca-3267-5c3e-981c-37ec756a06a2
-- title:
--   Joint Shape Uniq: filter neg
-- statement:
--   The Joint Shape Uniq construction uses the filter neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JointShapeUniqueAndDegWEq.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JointShapeUniqueAndDegWEq.lean#L25-L30

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointShapeUniqueAndDegWEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.JointShapeUniq

theorem GlobalTheory.JointShapeUniq.filter_neg {x y : List ℤ} (hx : ∀ v ∈ x, 0 < v) (hy : ∀ v ∈ y, v < 0) (k : ℕ) :
    (x ++ List.replicate k 0 ++ y).filter (fun v => decide (v < 0)) = y := by sorry

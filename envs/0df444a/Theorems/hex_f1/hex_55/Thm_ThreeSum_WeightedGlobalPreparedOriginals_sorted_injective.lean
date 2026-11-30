-- Prove2me | Theorems.hex_f1.hex_55.Thm_ThreeSum_WeightedGlobalPreparedOriginals_sorted_injective
-- name    : ThreeSum.WeightedGlobalPreparedOriginals.sorted_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T22:59:11.732185+00:00
-- url     : https://prove2.me/theorems/f155da75-d22c-453e-9a7c-8b03e0287741
-- title:
--   Weighted Global Prepared Originals: sorted injective
-- statement:
--   The Weighted Global Prepared Originals construction uses the sorted injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryPreparedOriginals.lean#L145-L152
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryPreparedOriginals.lean#L145-L152

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_34.hex_40.Def_Submission_Weighted_Global_TernaryArenaOriginalInputs
import Definitions.hex_d7.hex_c2.Def_Submission_Weighted_Global_LightTernaryColorPreparationProof
import Definitions.hex_ec.hex_e9.Def_Submission_Weighted_Global_TernaryComputedExtensionMenu
import Definitions.hex_04.hex_0a.Def_Submission_Weighted_Global_TernaryArenaSelectedSigned
import Definitions.hex_b7.hex_21.Def_Submission_Weighted_Global_TernaryPreparedOriginals
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalPreparedOriginals
open Light LightWeightedGlobalColorPreparation LightWeightedGlobalColorPreparationProof
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate WeightedGlobalArenaLayout
open WeightedGlobalArenaSeedData TernarySignedReduction TernarySignedLayout
open WeightedGlobalArenaSelectedSigned TernaryExtensionEncoding
set_option maxHeartbeats 6000000
variable {p : ℕ} [Fact p.Prime]
variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]

theorem ThreeSum.WeightedGlobalPreparedOriginals.sorted_injective (L : List ℤ) (h : L.Pairwise (· < ·)) :
    Function.Injective (fun i : Fin L.length => L.getD i.val 0) := by sorry

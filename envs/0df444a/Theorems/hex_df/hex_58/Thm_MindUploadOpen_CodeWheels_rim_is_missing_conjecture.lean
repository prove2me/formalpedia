-- Prove2me | Theorems.hex_df.hex_58.Thm_MindUploadOpen_CodeWheels_rim_is_missing_conjecture
-- name    : MindUploadOpen.CodeWheels.rim_is_missing_conjecture
-- status  : Disproved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T19:45:05.018231+00:00
-- url     : https://prove2.me/theorems/df58764f-e40a-58d4-a261-05587dfdcb3a
-- title:
--   Is the rim of a wheel always a missing codeword?
-- statement:
--   The conjecture is that for any wheel in a neural code containing the empty codeword, its rim does not belong to the code.
-- source:
--   Ruys de Perez, Matusevich, Shiu, Wheels: A new criterion for non-convexity of neural codes, Advances in Applied Mathematics 150 (2023), 102567. https://arxiv.org/html/2108.04995v2 . Continued as conjectures in Ahmed et al. (2025), Remark 3.25: https://arxiv.org/html/2510.20323v1 . Conjecture 5.10(i). The same wheel is quantified over all open realizations.

import Definitions.hex_64.hex_d5.Def_MOP_CodeWheels

theorem MindUploadOpen.CodeWheels.rim_is_missing_conjecture
    (n : ℕ) (C : MindUploadOpen.ConvexCodes.Code n)
    (hempty : (∅ : Finset (Fin n)) ∈ C)
    (s₁ s₂ s₃ t : Finset (Fin n))
    (h : MindUploadOpen.CodeWheels.Wheel C s₁ s₂ s₃ t) :
    t ∉ C := by
  sorry

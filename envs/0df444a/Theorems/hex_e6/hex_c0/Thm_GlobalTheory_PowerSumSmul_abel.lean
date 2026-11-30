-- Prove2me | Theorems.hex_e6.hex_c0.Thm_GlobalTheory_PowerSumSmul_abel
-- name    : GlobalTheory.PowerSumSmul.abel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:52:36.22881+00:00
-- url     : https://prove2.me/theorems/e6c035f4-5861-4dfd-a18c-943505600d50
-- title:
--   Power Sum Smul: abel
-- statement:
--   The Power Sum Smul construction uses the abel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsumSmul.lean#L53-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsumSmul.lean#L53-L64

import Mathlib
import Definitions.hex_89.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsumSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.PowerSumSmul
variable {ι : Type} [Fintype ι] {N : ℕ}

theorem GlobalTheory.PowerSumSmul.abel (w r : Fin N → ℝ) (h0 : ∑ k ∈ range N, ext r k = 0) :
    ∑ i, -(w i) * r i =
      ∑ i ∈ range (N - 1), (ext w (i + 1) - ext w i) * ∑ k ∈ range (i + 1), ext r k := by sorry

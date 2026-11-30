-- Prove2me | Theorems.hex_ea.hex_3e.Thm_GlobalTheory_det_complex_ne_zero_of_symplectic
-- name    : GlobalTheory.det_complex_ne_zero_of_symplectic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:20:32.892575+00:00
-- url     : https://prove2.me/theorems/ea3e825b-e08b-4b12-aa5a-f22cc861949e
-- title:
--   Global Theory: det complex ne zero of symplectic
-- statement:
--   The Global Theory construction uses the det complex ne zero of symplectic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRatDetNeZeroOfSymplectic.lean#L138-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRatDetNeZeroOfSymplectic.lean#L138-L187

import Mathlib
import Definitions.hex_62.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatDetNeZeroOfSymplectic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
variable {l : Type} [Fintype l] [DecidableEq l]

theorem GlobalTheory.det_complex_ne_zero_of_symplectic (γ : Matrix (l ⊕ l) (l ⊕ l) ℝ)
    (hγ : γ ∈ symplecticGroup l ℝ) :
    ((1 + γ).map Complex.ofRealHom + Complex.I • (J l ℝ * (1 - γ)).map Complex.ofRealHom).det
      ≠ 0 := by sorry

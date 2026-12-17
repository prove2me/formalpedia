-- Prove2me | Theorems.hex_f7.hex_38.Thm_GlobalTheory_WholeFlag_Glue_cramerCol_eq_mul
-- name    : GlobalTheory.WholeFlag.Glue.cramerCol_eq_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:13:40.447484+00:00
-- url     : https://prove2.me/theorems/f738f9d2-021b-5fac-a7da-da1cf1bf166f
-- title:
--   Glue: cramer Col eq mul
-- statement:
--   The Glue construction uses the cramer Col eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CramerTriBlockTriangular.lean#L35-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CramerTriBlockTriangular.lean#L35-L45

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_84.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CramerTriBlockTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
open scoped Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
variable {K : Type} [Field K] {g : ℕ}

theorem GlobalTheory.WholeFlag.Glue.cramerCol_eq_mul (H : Matrix (Fin (g + g)) (Fin g) K) (σ : ∀ k : ℕ, Fin k → Fin (g + g)) :
    cramerCol H σ = H * cramerTri H σ := by sorry

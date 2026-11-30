-- Prove2me | Theorems.hex_e1.hex_71.Thm_GlobalTheory_CartanRefl_exists_cartan_comm_quasiReflection
-- name    : GlobalTheory.CartanRefl.exists_cartan_comm_quasiReflection
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:40:28.560367+00:00
-- url     : https://prove2.me/theorems/e17121fa-4424-5720-86cf-26382c65583f
-- title:
--   Cartan Refl: exists cartan comm quasi Reflection
-- statement:
--   The Cartan Refl construction uses the exists cartan comm quasi Reflection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanInvolutionCommQuasiReflection.lean#L135-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanInvolutionCommQuasiReflection.lean#L135-L164

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_bc.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionCommQuasiReflection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.IndefR.Datum
open scoped ComplexOrder MatrixOrder
open GlobalTheory GlobalTheory.CartanRefl

theorem GlobalTheory.CartanRefl.exists_cartan_comm_quasiReflection : ∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℂ), Gᴴ = G → G.det ≠ 0 → ∀ x : Fin n → ℂ, star x ⬝ᵥ G *ᵥ x ≠ 0 → ∃ s, IsCartanInv G s ∧ ∀ c : ℂ, s * (1 + c • Matrix.vecMulVec x (star x ᵥ* G)) = (1 + c • Matrix.vecMulVec x (star x ᵥ* G)) * s := by sorry

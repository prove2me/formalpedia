-- Prove2me | Theorems.hex_f3.hex_bf.Thm_GlobalTheory_IdemNewton_mem_smul_top_iff_repr
-- name    : GlobalTheory.IdemNewton.mem_smul_top_iff_repr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:17:46.83245+00:00
-- url     : https://prove2.me/theorems/f3bfc2d6-f318-444e-9f32-a56d916fd2bb
-- title:
--   Idem Newton: mem smul top iff repr
-- statement:
--   The Idem Newton construction uses the mem smul top iff repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdempotentLiftAdicCompleteFreeAlgebra.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdempotentLiftAdicCompleteFreeAlgebra.lean#L10-L21

import Mathlib
import Definitions.hex_03.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentLiftAdicCompleteFreeAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct
open GlobalTheory GlobalTheory.IdemNewton
variable {A : Type} [CommRing A] {Λ : Type} [Ring Λ] [Algebra A Λ]

theorem GlobalTheory.IdemNewton.mem_smul_top_iff_repr {ι : Type} [Fintype ι] (b : Module.Basis ι A Λ) (J : Ideal A) (z : Λ) :
    z ∈ J • (⊤ : Submodule A Λ) ↔ ∀ i, b.repr z i ∈ J := by sorry

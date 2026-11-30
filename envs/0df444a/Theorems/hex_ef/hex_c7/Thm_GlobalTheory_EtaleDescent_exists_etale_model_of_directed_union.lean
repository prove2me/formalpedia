-- Prove2me | Theorems.hex_ef.hex_c7.Thm_GlobalTheory_EtaleDescent_exists_etale_model_of_directed_union
-- name    : GlobalTheory.EtaleDescent.exists_etale_model_of_directed_union
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:08:58.66245+00:00
-- url     : https://prove2.me/theorems/efc7b655-b534-47fd-bdc0-4062951cf2c4
-- title:
--   Etale Descent: exists etale model of directed union
-- statement:
--   The Etale Descent construction uses the exists etale model of directed union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleModelOfDirectedUnion.lean#L8-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleModelOfDirectedUnion.lean#L8-L34

import Mathlib
import Definitions.hex_6c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleModelOfDirectedUnion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.EtaleDescent
open TensorProduct

theorem GlobalTheory.EtaleDescent.exists_etale_model_of_directed_union :
    ∀ (R : Type) [CommRing R] (ι : Type) [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
      (Ri : ι → Subring R), Monotone Ri → (∀ x, ∃ i, x ∈ Ri i) →
      ∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A],
        ∃ (i : ι) (Ai : Type) (_ : CommRing Ai) (_ : Algebra (Ri i) Ai),
          Algebra.Etale (Ri i) Ai ∧ Nonempty (TensorProduct (Ri i) R Ai ≃ₐ[R] A) := by sorry

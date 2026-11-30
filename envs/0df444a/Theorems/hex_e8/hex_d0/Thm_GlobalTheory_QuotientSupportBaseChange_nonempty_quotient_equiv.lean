-- Prove2me | Theorems.hex_e8.hex_d0.Thm_GlobalTheory_QuotientSupportBaseChange_nonempty_quotient_equiv
-- name    : GlobalTheory.QuotientSupportBaseChange.nonempty_quotient_equiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:18:27.66381+00:00
-- url     : https://prove2.me/theorems/e8d07b17-b82c-5ada-be59-5e63e40f38a7
-- title:
--   Quotient Support Base Change: nonempty quotient equiv
-- statement:
--   The Quotient Support Base Change construction uses the nonempty quotient equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportQuotientIff.lean#L27-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportQuotientIff.lean#L27-L42

import Mathlib
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportQuotientIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits TensorProduct
open GlobalTheory GlobalTheory.QuotientSupportBaseChange

theorem GlobalTheory.QuotientSupportBaseChange.nonempty_quotient_equiv {R A M N ι : Type} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module A N]
    [IsScalarTower R A N] (f : M →ₗ[R] N) (hf : IsBaseChange A f) (s : ι → M) :
    Nonempty ((A ⊗[R] (M ⧸ Submodule.span R (Set.range s))) ≃ₗ[A]
      N ⧸ Submodule.span A (Set.range fun i => f (s i))) := by sorry

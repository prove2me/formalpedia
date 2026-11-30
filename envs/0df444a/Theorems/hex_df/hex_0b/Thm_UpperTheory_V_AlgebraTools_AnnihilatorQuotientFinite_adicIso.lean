-- Prove2me | Theorems.hex_df.hex_0b.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_adicIso
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.adicIso
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:27:46.623167+00:00
-- url     : https://prove2.me/theorems/df0b18f5-0d7d-563d-8b60-4ad8454f391c
-- title:
--   Annihilator Quotient Finite: adic Iso
-- statement:
--   The Annihilator Quotient Finite construction uses the adic Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L454-L481
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L454-L481

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.adicIso :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N] (I : Ideal R) [IsAdicComplete I M] [IsAdicComplete I N] (f : ∀ r : ℕ, M →ₗ[R] N ⧸ (I ^ r • ⊤ : Submodule R N)), (∀ r x, Submodule.factor (Submodule.smul_mono (Ideal.pow_le_pow_right (Nat.le_succ r)) le_rfl) (f (r + 1) x) = f r x) → (∀ r, Function.Surjective (f r)) → (∀ r, LinearMap.ker (f r) = I ^ r • ⊤) → ∃ F : M ≃ₗ[R] N, ∀ r x, Submodule.Quotient.mk (F x) = f r x := by sorry

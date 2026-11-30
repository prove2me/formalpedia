-- Prove2me | Theorems.hex_e6.hex_79.Thm_UpperTheory_V_AlgebraTools_flag_chars_unique
-- name    : UpperTheory.V.AlgebraTools.flag_chars_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:28:02.09304+00:00
-- url     : https://prove2.me/theorems/e67987ef-dd4b-5101-8d35-30c528f67f77
-- title:
--   Algebra Tools: flag chars unique
-- statement:
--   The Algebra Tools construction uses the flag chars unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/FlagCharsUnique.lean#L45-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/FlagCharsUnique.lean#L45-L103

import Mathlib
import Definitions.hex_43.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_SepChars
import Definitions.hex_e3.hex_0c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraBis
import Definitions.hex_ef.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_FlagCharsUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct

theorem UpperTheory.V.AlgebraTools.flag_chars_unique :
    ∀ {R Γ : Type} [CommRing R] [IsLocalRing R] [Group Γ] {n : ℕ} (r : Γ →* GL (Fin n) R) (ψ ψ' : Fin n → Γ →* Rˣ) (g g' : GL (Fin n) R), (n : Cardinal) ≤ Cardinal.mk (ResidueField R) → Function.Injective (fun i => (residue R : R →* ResidueField R).comp ((Units.coeHom R).comp (ψ i))) → (∀ i s, residue R (ψ i s) = residue R (ψ' i s)) → (∀ s, (∀ i j, j < i → (g * r s * g⁻¹ : GL (Fin n) R) i j = 0) ∧ ∀ i, (g * r s * g⁻¹ : GL (Fin n) R) i i = (ψ i s : R)) → (∀ s, (∀ i j, j < i → (g' * r s * g'⁻¹ : GL (Fin n) R) i j = 0) ∧ ∀ i, (g' * r s * g'⁻¹ : GL (Fin n) R) i i = (ψ' i s : R)) → ψ = ψ' ∧ ∀ i j, j < i → (g * g'⁻¹ : GL (Fin n) R) i j = 0 := by sorry

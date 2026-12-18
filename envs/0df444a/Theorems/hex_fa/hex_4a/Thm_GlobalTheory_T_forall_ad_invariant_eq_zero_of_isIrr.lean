-- Prove2me | Theorems.hex_fa.hex_4a.Thm_GlobalTheory_T_forall_ad_invariant_eq_zero_of_isIrr
-- name    : GlobalTheory.T.forall_ad_invariant_eq_zero_of_isIrr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T11:02:43.668722+00:00
-- url     : https://prove2.me/theorems/fa4a110c-7dc5-55e6-8923-f652af9c87ec
-- title:
--   T: forall ad invariant eq zero of is Irr
-- statement:
--   The T construction uses the forall ad invariant eq zero of is Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/Sl2AdjointNoInvariantOfIrreducibleStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/Sl2AdjointNoInvariantOfIrreducibleStatement.lean#L10-L11

import Mathlib
import Definitions.hex_f6.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2AdjointNoInvariantOfIrreducible
import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_29.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordConjOfCoord
import Definitions.hex_3e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2AdjointNoInvariantOfIrreducibleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory.Sl2Ad
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.forall_ad_invariant_eq_zero_of_isIrr : ∀ {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {Γ : Type} [Group Γ] (ρ : Γ →* GL (Fin 2) K), IsIrr ρ → ∀ v : Fin 3 → K, (∀ g, ad (ρ g) *ᵥ v = v) → v = 0 := by sorry

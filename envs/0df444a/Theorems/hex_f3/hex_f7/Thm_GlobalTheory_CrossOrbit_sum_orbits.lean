-- Prove2me | Theorems.hex_f3.hex_f7.Thm_GlobalTheory_CrossOrbit_sum_orbits
-- name    : GlobalTheory.CrossOrbit.sum_orbits
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:06:28.206908+00:00
-- url     : https://prove2.me/theorems/f3f7970a-bb86-438f-8a11-6d7a577c30a4
-- title:
--   Cross Orbit: sum orbits
-- statement:
--   The Cross Orbit construction uses the sum orbits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterSemidirectOrbitCrossTerms.lean#L82-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterSemidirectOrbitCrossTerms.lean#L82-L107

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_VirtualCharactersMulComapConjIndLinear
import Definitions.hex_4b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVirtualCharacterSemidirectOrbitCrossTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CrossOrbit
variable {G Γ : Type} [Group G] [Group Γ] [Fintype Γ]

theorem GlobalTheory.CrossOrbit.sum_orbits (hp : (Nat.card Γ).Prime) (F : Finset Γ → ℂ) :
    ∑ S : Finset Γ, (if S ≠ ∅ ∧ S ≠ Finset.univ then F S else 0) =
      ∑ q : MulAction.orbitRel.Quotient Γ (Finset Γ),
        if q.out ≠ ∅ ∧ q.out ≠ Finset.univ then ∑ u : Γ, F (u • q.out) else 0 := by sorry

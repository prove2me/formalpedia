-- Prove2me | Theorems.hex_e8.hex_29.Thm_GlobalTheory_CrossOrbit_crossTerm_shift
-- name    : GlobalTheory.CrossOrbit.crossTerm_shift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:05:28.592624+00:00
-- url     : https://prove2.me/theorems/e8298b6b-92b1-4dd7-8dbd-a9a5ef97f808
-- title:
--   Cross Orbit: cross Term shift
-- statement:
--   The Cross Orbit construction uses the cross Term shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterSemidirectOrbitCrossTerms.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterSemidirectOrbitCrossTerms.lean#L15-L22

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

theorem GlobalTheory.CrossOrbit.crossTerm_shift (φ : Γ →* MulAut G) (a b : G → ℂ) (S : Finset Γ) (u : Γ) (g : G) :
    crossTerm φ a b S (φ u⁻¹ g) = crossTerm φ a b (u • S) g := by sorry

-- Prove2me | Theorems.hex_db.hex_cf.Thm_GlobalTheory_CrossOrbit_smul_ne_empty_univ
-- name    : GlobalTheory.CrossOrbit.smul_ne_empty_univ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:05:40.325801+00:00
-- url     : https://prove2.me/theorems/dbcf8d7a-3db2-4c2c-8b5c-f411a0fb5c80
-- title:
--   Cross Orbit: smul ne empty univ
-- statement:
--   The Cross Orbit construction uses the smul ne empty univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterSemidirectOrbitCrossTerms.lean#L67-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterSemidirectOrbitCrossTerms.lean#L67-L75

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

theorem GlobalTheory.CrossOrbit.smul_ne_empty_univ {S : Finset Γ} (u : Γ) :
    (u • S ≠ ∅ ∧ u • S ≠ Finset.univ) ↔ (S ≠ ∅ ∧ S ≠ Finset.univ) := by sorry

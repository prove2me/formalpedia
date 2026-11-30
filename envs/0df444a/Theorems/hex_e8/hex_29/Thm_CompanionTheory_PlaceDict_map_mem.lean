-- Prove2me | Theorems.hex_e8.hex_29.Thm_CompanionTheory_PlaceDict_map_mem
-- name    : CompanionTheory.PlaceDict.map_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:38:56.446358+00:00
-- url     : https://prove2.me/theorems/e8290ae5-a5f5-5c08-b41f-5c3053da4237
-- title:
--   Place Dict: map mem
-- statement:
--   The Place Dict construction uses the map mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/HeckeStandardModules/ExistsCen.lean#L76-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/HeckeStandardModules/ExistsCen.lean#L76-L82

import Mathlib
import Definitions.hex_e5.hex_a9.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_ExistsCen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
open scoped Pointwise
noncomputable section
open CompanionTheory CompanionTheory.PlaceDict
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]

theorem CompanionTheory.PlaceDict.map_mem [Algebra.IsAlgebraic E Ω] (A : ValuationSubring Ω) (g : Ω ≃ₐ[E] Ω)
    (hg : ∀ b : 𝓞 Ω, g • b ∈ cen A → b ∈ cen A) {x : Ω} (hx : x ∈ A) : g x ∈ A := by sorry

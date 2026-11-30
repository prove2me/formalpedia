-- Prove2me | Theorems.hex_e6.hex_3b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RelativeDifferentValues_idealVal_vp_self
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues.idealVal_vp_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:01:44.53748+00:00
-- url     : https://prove2.me/theorems/e63bd2b1-27f8-4d55-bd85-63aa8603f3de
-- title:
--   Relative Different Values: ideal Val vp self
-- statement:
--   The Relative Different Values construction uses the ideal Val vp self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/RelativeDifferentValues.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/RelativeDifferentValues.lean#L82-L84

import Mathlib
import Definitions.hex_c9.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_RelativeDifferentValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues

theorem GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues.idealVal_vp_self {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
    {p : ℕ} (h : (p : 𝓞 E) ∈ P.asIdeal) : idealVal_vp p P (Ideal.span {(p : 𝓞 E)}) = 1 := by sorry

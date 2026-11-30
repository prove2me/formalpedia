-- Prove2me | Theorems.hex_e1.hex_da.Thm_Formalism_MainNotions_V_Pf_V2_length_hom_le
-- name    : Formalism.MainNotions.V.Pf.V2.length_hom_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:39:23.527573+00:00
-- url     : https://prove2.me/theorems/e1da0427-4d30-46a4-b24c-17ca4cf687b4
-- title:
--   V2: length hom le
-- statement:
--   The V2 construction uses the length hom le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/CardOfIsFiniteLength.lean#L79-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/CardOfIsFiniteLength.lean#L79-L114

import Mathlib
import Definitions.hex_34.hex_07.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_CardOfIsFiniteLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2
open IsLocalRing
variable {O : Type*} [CommRing O] [IsLocalRing O]
  {Q : Type*} [AddCommGroup Q] [Module O Q]

theorem Formalism.MainNotions.V.Pf.V2.length_hom_le (hQ : Module.length O ((O ⧸ maximalIdeal O) →ₗ[O] Q) ≤ 1)
    {M : Type*} [AddCommGroup M] [Module O M] (h : IsFiniteLength O M) :
    Module.length O (M →ₗ[O] Q) ≤ Module.length O M := by sorry

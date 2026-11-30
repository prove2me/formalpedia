-- Prove2me | Theorems.hex_f9.hex_f9.Thm_UpperTheory_V_AlgebraTools_mem_support_baseChange
-- name    : UpperTheory.V.AlgebraTools.mem_support_baseChange
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:08:03.10101+00:00
-- url     : https://prove2.me/theorems/f9f9e998-4df5-4d66-aca2-345b7e60251d
-- title:
--   Algebra Tools: mem support base Change
-- statement:
--   The Algebra Tools construction uses the mem support base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaSuppBc.lean#L5-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaSuppBc.lean#L5-L21

import Mathlib
import Definitions.hex_99.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaSuppBc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing

theorem UpperTheory.V.AlgebraTools.mem_support_baseChange :
    ∀ (R B : Type) [CommRing R] [CommRing B] [Algebra R B] (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
      (Q : PrimeSpectrum B), Q ∈ Module.support B (TensorProduct R B M) ↔
        PrimeSpectrum.comap (algebraMap R B) Q ∈ Module.support R M := by sorry

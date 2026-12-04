-- Prove2me | Theorems.hex_e1.hex_8a.Thm_UpperTheory_V_Ws_quadEx
-- name    : UpperTheory.V.Ws.quadEx
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:03:20.499478+00:00
-- url     : https://prove2.me/theorems/e18a9953-567c-596a-935a-bc5549ec932d
-- title:
--   Ws: quad Ex
-- statement:
--   The Ws construction uses the quad Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FrobeniusFields/QuadEx.lean#L75-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FrobeniusFields/QuadEx.lean#L75-L118

import Definitions.hex_d5.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_ExistsResQ
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_37.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_DecCyc
import Definitions.hex_ec.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompIne
import Definitions.hex_a7.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsOnto
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Definitions.hex_89.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_QuadEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.quadEx :
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (s : ℤˣ) (S : Finset ℕ), (∀ q ∈ S, q.Prime) → ∃ (p : ℕ) (η : G ℚ Ω →* ℤˣ), QuadAt p s S η := by sorry

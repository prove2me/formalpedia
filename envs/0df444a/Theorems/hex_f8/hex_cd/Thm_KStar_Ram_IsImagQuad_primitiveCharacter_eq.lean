-- Prove2me | Theorems.hex_f8.hex_cd.Thm_KStar_Ram_IsImagQuad_primitiveCharacter_eq
-- name    : KStar.Ram.IsImagQuad.primitiveCharacter_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:42:28.377543+00:00
-- url     : https://prove2.me/theorems/f8cd6cc2-d400-5efb-be79-bdfa88dd99ba
-- title:
--   Is Imag Quad: primitive Character eq
-- statement:
--   The Is Imag Quad construction uses the primitive Character eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/QuadraticCharacterLegendreSymbol.lean#L69-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/QuadraticCharacterLegendreSymbol.lean#L69-L80

import Definitions.hex_90.hex_b1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_CondDvd
import Definitions.hex_01.hex_b0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Average
import Definitions.hex_f3.hex_02.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_QuadraticCharacterLegendreSymbol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N]

theorem KStar.Ram.IsImagQuad.primitiveCharacter_eq {d : ℕ} [Fact d.Prime] {ψ : DirichletCharacter ℂ N}
    (h : IsImagQuad ψ d) (m : ℕ) :
    ψ.primitiveCharacter (m : ZMod ψ.conductor) = (legendreSym d m : ℂ) := by sorry

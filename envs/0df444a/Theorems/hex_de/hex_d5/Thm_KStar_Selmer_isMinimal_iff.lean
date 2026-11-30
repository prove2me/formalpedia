-- Prove2me | Theorems.hex_de.hex_d5.Thm_KStar_Selmer_isMinimal_iff
-- name    : KStar.Selmer.isMinimal_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:48:17.015303+00:00
-- url     : https://prove2.me/theorems/ded54bd8-d5aa-433c-af64-c1d461560b2f
-- title:
--   Selmer: is Minimal iff
-- statement:
--   The Selmer construction uses the is Minimal iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/H1cEqH1.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/H1cEqH1.lean#L69-L71

import Mathlib
import Definitions.hex_7f.hex_cc.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_H1cEqH1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Selmer
open Matrix Module
variable {R : Type*} [CommRing R] {m n m' n' : Type*}

theorem KStar.Selmer.isMinimal_iff [IsLocalRing R] (Φ : Matrix m n R) :
    IsMinimal Φ ↔ ∀ i j, Φ i j ∈ IsLocalRing.maximalIdeal R := by sorry

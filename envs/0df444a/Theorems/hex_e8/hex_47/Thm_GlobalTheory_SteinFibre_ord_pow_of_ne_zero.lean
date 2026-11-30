-- Prove2me | Theorems.hex_e8.hex_47.Thm_GlobalTheory_SteinFibre_ord_pow_of_ne_zero
-- name    : GlobalTheory.SteinFibre.ord_pow_of_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:06:12.534804+00:00
-- url     : https://prove2.me/theorems/e8479c7f-4dd2-43dd-8ea9-b0e06174931a
-- title:
--   Stein Fibre: ord pow of ne zero
-- statement:
--   The Stein Fibre construction uses the ord pow of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformizerOrderMultiplicative.lean#L47-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformizerOrderMultiplicative.lean#L47-L60

import Mathlib
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
import Definitions.hex_55.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizerOrderMultiplicative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
open GlobalTheory GlobalTheory.SteinFibre

theorem GlobalTheory.SteinFibre.ord_pow_of_ne_zero {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (z : X) (f : X.functionField) (hf : f ≠ 0) (n : ℕ) :
    Scheme.ord (f ^ n) z = n * Scheme.ord f z := by sorry

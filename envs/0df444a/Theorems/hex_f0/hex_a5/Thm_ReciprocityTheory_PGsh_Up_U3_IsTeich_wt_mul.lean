-- Prove2me | Theorems.hex_f0.hex_a5.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_wt_mul
-- name    : ReciprocityTheory.PGsh.Up.U3.IsTeich.wt_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T11:06:34.746052+00:00
-- url     : https://prove2.me/theorems/f0a5f602-5f24-5f94-b179-b921b5499fff
-- title:
--   Is Teich: wt mul
-- statement:
--   The Is Teich construction uses the wt mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/SumLambdaWeight.lean#L70-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/SumLambdaWeight.lean#L70-L72

import Definitions.hex_63.hex_be.Def_ReciprocityTheory_DualLattices_TensorSpan
import Definitions.hex_3f.hex_a8.Def_ReciprocityTheory_DualLattices_VIntCastLtOneOfDvd
import Definitions.hex_26.hex_54.Def_ReciprocityTheory_DualLattices_SumLambdaWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Up.U3
open ReciprocityTheory.PGsh.L2
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [Field C] {v : Valuation C NNReal}
  {R : Type} [CommRing R] [Algebra R C]
open ReciprocityTheory.PGsh.Up.U3.IsTeich
variable {ω : ZMod p → C} (hω : IsTeich v ω)
include hω

theorem ReciprocityTheory.PGsh.Up.U3.IsTeich.wt_mul (a b : ZMod p) : wt ω (a * b) = wt ω a * wt ω b := by sorry

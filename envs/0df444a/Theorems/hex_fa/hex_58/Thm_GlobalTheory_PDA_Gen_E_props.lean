-- Prove2me | Theorems.hex_fa.hex_58.Thm_GlobalTheory_PDA_Gen_E_props
-- name    : GlobalTheory.PDA.Gen.E_props
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:09:16.367435+00:00
-- url     : https://prove2.me/theorems/fa58a8a3-abaf-5204-a69f-b6ae211f270b
-- title:
--   Gen: E props
-- statement:
--   The Gen construction uses the E props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersOfGenerators.lean#L172-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersOfGenerators.lean#L172-L188

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_d0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA PowerSeries
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Gen
variable {B : Type} [CommRing B]
variable {ι : Type} (x : ι → B) (g : ι → ℕ → B)
variable {x g}

theorem GlobalTheory.PDA.Gen.E_props (h0 : ∀ i, g i 0 = 1) (h1 : ∀ i, g i 1 = x i)
    (hJ : ∀ i n, n ≠ 0 → g i n ∈ Ideal.span (Set.range x))
    (hm : ∀ i m n, g i m * g i n = ((m + n).choose m : B) * g i (m + n)) (c : ι →₀ B) :
    coeff 0 (E g c) = 1 ∧ coeff 1 (E g c) = L x c ∧
      (∀ n, n ≠ 0 → coeff n (E g c) ∈ Ideal.span (Set.range x)) ∧ IsExpType (E g c) := by sorry

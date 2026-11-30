-- Prove2me | Theorems.hex_de.hex_bb.Thm_GlobalTheory_prod_X_sub_C_dvd_pow_of_isRoot
-- name    : GlobalTheory.prod_X_sub_C_dvd_pow_of_isRoot
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:34:45.984658+00:00
-- url     : https://prove2.me/theorems/debb44e0-ae55-5005-afff-1309f2559342
-- title:
--   Global Theory: prod X sub C dvd pow of is Root
-- statement:
--   The Global Theory construction uses the prod X sub C dvd pow of is Root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolyPowMulEqOne.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolyPowMulEqOne.lean#L9-L19

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_b9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyPowMulEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory

theorem GlobalTheory.prod_X_sub_C_dvd_pow_of_isRoot (g : ℂ[X]) :
    ∀ s : Multiset ℂ, (∀ a ∈ s, g.IsRoot a) →
      (s.map fun a => X - C a).prod ∣ g ^ Multiset.card s := by sorry

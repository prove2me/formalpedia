-- Prove2me | Theorems.hex_e9.hex_06.Thm_GlobalTheory_K5_KummerCup_p_div_mem
-- name    : GlobalTheory.K5.KummerCup.p_div_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:32:29.50007+00:00
-- url     : https://prove2.me/theorems/e9060878-5a53-5c5d-9de2-5ec913191ed5
-- title:
--   Kummer Cup: p div mem
-- statement:
--   The Kummer Cup construction uses the p div mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HodgeTateCupKummerClassesEqDlogDeterminant.lean#L65-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HodgeTateCupKummerClassesEqDlogDeterminant.lean#L65-L89

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_a0.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCochainEqDlogCombinationFiniteLevelStatement
import Definitions.hex_6c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCochainCupProductCongruenceStatement
import Definitions.hex_6b.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HodgeTateCupKummerClassesEqDlogDeterminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.KummerCup
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.K5.KummerCup.p_div_mem (T : Tower p Ω) {n : ℕ} (hn : 1 ≤ n) :
    (p : Ω) / (T.ζ n - 1) ∈ integralClosure (O0 p) Ω := by sorry

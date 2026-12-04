-- Prove2me | Theorems.hex_df.hex_58.Thm_GlobalTheory_LKRes_ResSplit_frobenius_pow_root_of_unity
-- name    : GlobalTheory.LKRes.ResSplit.frobenius_pow_root_of_unity
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:16:15.018263+00:00
-- url     : https://prove2.me/theorems/df58fe43-d333-5596-a883-6c876d00c121
-- title:
--   Res Split: frobenius pow root of unity
-- statement:
--   The Res Split construction uses the frobenius pow root of unity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPowRootOfUnity.lean#L97-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPowRootOfUnity.lean#L97-L105

import Mathlib
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_5b.hex_cd.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CycFieldA
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))

theorem GlobalTheory.LKRes.ResSplit.frobenius_pow_root_of_unity {N : ℕ} (hN : ¬ p ∣ N) {ζ : PadicAlgCl p} (hζ : ζ ^ N = 1) (i : ℕ) :
    (frobK p (Q0 p) ^ i) ζ = ζ ^ p ^ i := by sorry

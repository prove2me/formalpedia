-- Prove2me | Theorems.hex_fb.hex_96.Thm_GlobalTheory_TameConjInv_exists_frob_pow
-- name    : GlobalTheory.TameConjInv.exists_frob_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:21:01.016544+00:00
-- url     : https://prove2.me/theorems/fb961071-d8bc-5810-acb7-45e36a4a6487
-- title:
--   Tame Conj Inv: exists frob pow
-- statement:
--   The Tame Conj Inv construction uses the exists frob pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertiaTorsionQuotientConjInvariantDecomposition.lean#L182-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertiaTorsionQuotientConjInvariantDecomposition.lean#L182-L194

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedOfPowFixed
import Definitions.hex_1d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaTorsionQuotientConjInvariantDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open Pointwise
open GlobalTheory GlobalTheory.TameConjInv
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]

theorem GlobalTheory.TameConjInv.exists_frob_pow (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k] (σ : k →+* k)
    (x : k) (hx : IsAlgebraic (ZMod p) x) : ∃ i : ℕ, σ x = x ^ p ^ i := by sorry

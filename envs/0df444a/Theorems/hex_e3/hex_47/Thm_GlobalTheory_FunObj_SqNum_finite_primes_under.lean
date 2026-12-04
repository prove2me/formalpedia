-- Prove2me | Theorems.hex_e3.hex_47.Thm_GlobalTheory_FunObj_SqNum_finite_primes_under
-- name    : GlobalTheory.FunObj.SqNum.finite_primes_under
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:36:31.104708+00:00
-- url     : https://prove2.me/theorems/e347cdf6-26a0-5f10-8315-1c0718f10d9a
-- title:
--   Sq Num: finite primes under
-- statement:
--   The Sq Num construction uses the finite primes under property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FinitePrimesUnder.lean#L146-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FinitePrimesUnder.lean#L146-L151

import Mathlib
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_VpBounds
import Definitions.hex_7e.hex_67.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_LeafHypothesesConst
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOfBalanced
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField Polynomial
open scoped Pointwise nonZeroDivisors
open Formalism.DivisionValues (vw)
open Formalism.PairingDivisionLocalBalance (wt)
open Formalism.L2.Host (HChar embTau)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples
open GlobalTheory GlobalTheory.FunObj
open GlobalTheory.FunObj.SqNum
variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {σ}

theorem GlobalTheory.FunObj.SqNum.finite_primes_under {p : Formalism.PairingDivisionLocalBalance.Pl K → Prop} (h : {w | p w}.Finite) :
    {l : ℕ | l.Prime ∧ ∃ w, p w ∧ (l : 𝓞 K) ∈ w.asIdeal}.Finite := by sorry

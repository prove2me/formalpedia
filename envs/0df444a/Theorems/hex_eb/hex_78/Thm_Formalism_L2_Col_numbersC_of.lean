-- Prove2me | Theorems.hex_eb.hex_78.Thm_Formalism_L2_Col_numbersC_of
-- name    : Formalism.L2.Col.numbersC_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:59:28.832712+00:00
-- url     : https://prove2.me/theorems/eb781807-99c1-5c09-acc1-4d3f004707fd
-- title:
--   Col: numbers C of
-- statement:
--   The Col construction uses the numbers C of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/SummandSlopeAtDecoratedLattice.lean#L115-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/SummandSlopeAtDecoratedLattice.lean#L115-L140

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
variable (Pr R)

theorem Formalism.L2.Col.numbersC_of (u : Pr.Word) {C₀ a b' L eta S : ℝ} (hL : 1 ≤ L) (hv : 1 ≤ vC X) (hav : Real.log (a * vC X) ≤ L)
    (hb : 1 ≤ b') (hba : b' ≤ a) (hT : logTC Pr u ≤ C₀ * R.m * L) (hg : loggC Pr ≤ C₀ * L) (he : 0 ≤ eta) (hS : 0 ≤ S)
    (hsm : S + eta + (R.m : ℝ) * R.t ≤ b') (hsq : (R.N R.m : ℝ) ^ 2 * (L + logTC Pr u) ≤ R.N R.m * b')
    (hlin : (R.N R.m : ℝ) * L + logTC Pr u ≤ b') (hpow : (1 + 2 * C₀) * (R.m : ℝ) ^ 3 * R.N R.m ≤ b') :
    NumbersC Pr R u C₀ a b' L eta S := by sorry

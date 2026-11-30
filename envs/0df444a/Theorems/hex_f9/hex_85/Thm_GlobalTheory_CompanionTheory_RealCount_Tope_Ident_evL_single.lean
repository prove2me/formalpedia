-- Prove2me | Theorems.hex_f9.hex_85.Thm_GlobalTheory_CompanionTheory_RealCount_Tope_Ident_evL_single
-- name    : GlobalTheory.CompanionTheory.RealCount.Tope.Ident.evL_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:04:58.002051+00:00
-- url     : https://prove2.me/theorems/f9856913-2655-5e8f-9d4f-9999dc02d4ae
-- title:
--   Ident: ev L single
-- statement:
--   The Ident construction uses the ev L single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightPolynomialTraceIdentity.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightPolynomialTraceIdentity.lean#L19-L21

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_84.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CPoly
import Definitions.hex_35.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialCoefficientComparison
import Definitions.hex_88.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightPolynomialTraceIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.Tope
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.Tope GlobalTheory.CompanionTheory.RealCount.Tope.Ident
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealCount.Tope.Ident.evL_single (z : Fin n → ℂˣ) (μ : Fin n → ℤ) (c : ℂ) :
    evL z (AddMonoidAlgebra.single μ c) = c * ∏ a, ((z a : ℂ) ^ μ a) := by sorry

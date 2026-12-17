-- Prove2me | Theorems.hex_f4.hex_b7.Thm_GlobalTheory_linForm_pow_expand
-- name    : GlobalTheory.linForm_pow_expand
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:06:17.95449+00:00
-- url     : https://prove2.me/theorems/f4b730a3-f98a-5392-933e-fa1a0d6e4bf3
-- title:
--   Global Theory: lin Form pow expand
-- statement:
--   The Global Theory construction uses the lin Form pow expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialPowerEqOfIntegralPoints.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialPowerEqOfIntegralPoints.lean#L9-L16

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_18.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordUShimOf
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialPowerEqOfIntegralPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped Classical
open GlobalTheory

theorem GlobalTheory.linForm_pow_expand {ι : Type} [Fintype ι] (n : ℕ) (Λ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    (t : ι → ℝ) :
    Λ ((∑ x, MvPolynomial.C (t x) * MvPolynomial.X x) ^ n) =
      ∑ s : Fin n → ι, (∏ i, t (s i)) * Λ (∏ i, MvPolynomial.X (s i)) := by sorry

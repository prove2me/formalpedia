-- Prove2me | Theorems.hex_ed.hex_65.Thm_angCoeff_finset_sum
-- name    : angCoeff_finset_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:22.542169+00:00
-- url     : https://prove2.me/theorems/ed652692-c68c-5fc0-a6e7-1a5d162a7fbe
-- title:
--   ang Coeff finset sum: ang Coeff finset sum
-- statement:
--   The ang Coeff finset sum construction uses the ang Coeff finset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2374-L2388
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2374-L2388

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem angCoeff_finset_sum {R : ℝ} (s : Finset ℤ) (c : ℤ → ℂ) (f : ℤ → ℂ → ℂ)
    (hf : ∀ n ∈ s, ContinuousOn (f n) (ball 0 R)) (m : ℤ) {ρ : ℝ} (hρ : |ρ| < R) :
    angCoeff (fun z => ∑ n ∈ s, c n * f n z) m ρ = ∑ n ∈ s, c n * angCoeff (f n) m ρ := by sorry

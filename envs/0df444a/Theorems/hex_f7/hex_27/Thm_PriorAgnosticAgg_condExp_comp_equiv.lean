-- Prove2me | Theorems.hex_f7.hex_27.Thm_PriorAgnosticAgg_condExp_comp_equiv
-- name    : PriorAgnosticAgg.condExp_comp_equiv
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:01:08.923064+00:00
-- url     : https://prove2.me/theorems/f7279c6b-ea12-598d-8113-ad99392a3519
-- title:
--   Conditional expectation commutes with measurable equivalences
-- statement:
--   Let $e:X\to Y$ be a measurable equivalence, $\mu$ a finite measure on $X$, $\mathcal G$ a sub-$\sigma$-algebra of $Y$, and $g:Y\to\mathbb R$ integrable for the image measure $e_\#\mu$. Then
--   $$\mathbb E_\mu\big[g\circ e\,\big|\,e^{-1}\mathcal G\big]=\mathbb E_{e_\#\mu}\big[g\,\big|\,\mathcal G\big]\circ e\qquad\mu\text{-a.e.}$$
--
--   In words, conditional expectations commute with relabelling the sample space. This is the tool that transports reports and Bayesian forecasts between an instance and its relabelled versions (experts exchanged, states mirrored).
-- source:
--   Standard measure theory (change of variables for conditional expectations); used for the relabelling symmetries of arXiv:2604.24517v2, Section 2

import Mathlib

open MeasureTheory Set

namespace PriorAgnosticAgg
theorem condExp_comp_equiv {X Y : Type*} (m : MeasurableSpace Y) [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ : Measure X) [IsFiniteMeasure μ] (hm : m ≤ mY)
    (g : Y → ℝ) (hg : Integrable g (μ.map e)) :
    condExp (m.comap e) μ (g ∘ e) =ᵐ[μ] (condExp m (μ.map e) g) ∘ e := by sorry
end PriorAgnosticAgg

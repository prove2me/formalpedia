-- Prove2me | Theorems.hex_fb.hex_c7.Thm_CtxBilateralTrade_fact_C_1
-- name    : CtxBilateralTrade.fact_C_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:27:01.59379+00:00
-- url     : https://prove2.me/theorems/fbc75780-a219-5db5-8d5c-85a20540f3e7
-- title:
--   Fact C.1 — volume scales by γ^d under dilation by γ > 0
-- statement:
--   For every $d$, every set $K\subseteq\mathbb R^d$ and every $\gamma>0$, $\mathrm{Vol}(\gamma K)=\gamma^d\,\mathrm{Vol}(K)$ (Lebesgue outer measure).
--
--   Differences from the source:
--   - generalization: a body K ∈ ℝ^d with volume Vol(K) → any set K ⊆ ℝ^d, with Lebesgue outer measure; reason: every body is a set; the identity holds for outer measure, so the Lean statement specializes to the source
--   - encoding: volumes Vol(·) in ℝ → Lebesgue (outer) measure `MeasureTheory.volume` valued in ℝ≥0∞, constants via `ENNReal.ofReal`; reason: Lean convention; on the bounded sets of the source the values are finite and equal
-- source:
--   Cosson, Fusco, Gupta, Leonardi, Paes Leme and Russo, Contextual Online Bilateral Trade, arXiv:2602.12903v1, Fact C.1, p. 26 (PDF p. 27)

import Definitions.hex_c9.hex_c9.Def_CtxBilateralTrade_Geom_steiner

open scoped RealInnerProductSpace Pointwise

namespace CtxBilateralTrade

/-- arXiv:2602.12903v1, Fact C.1, p. 26: scaling a body `K ⊆ ℝ^d` by `γ > 0` multiplies its
volume by `γ^d` (stated for every set, with Lebesgue outer measure). -/
theorem fact_C_1 (d : ℕ) (K : Set (Euc d)) (γ : ℝ) (hγ : 0 < γ) :
    MeasureTheory.volume (γ • K) = ENNReal.ofReal (γ ^ d) * MeasureTheory.volume K := by sorry

end CtxBilateralTrade

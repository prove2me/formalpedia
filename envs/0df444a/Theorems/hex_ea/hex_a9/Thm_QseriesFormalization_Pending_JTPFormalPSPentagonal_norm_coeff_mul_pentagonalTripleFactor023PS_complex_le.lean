-- Prove2me | Theorems.hex_ea.hex_a9.Thm_QseriesFormalization_Pending_JTPFormalPSPentagonal_norm_coeff_mul_pentagonalTripleFactor023PS_complex_le
-- name    : QseriesFormalization.Pending.JTPFormalPSPentagonal.norm_coeff_mul_pentagonalTripleFactor023PS_complex_le
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-23T14:33:59.123583+00:00
-- url     : https://prove2.me/theorems/eaa930aa-87f1-4feb-b106-b8141f7de14a
-- title:
--   Coefficient bound after multiplying by one triple factor
-- statement:
--   Let $P\in\mathbb{C}[[X]]$ and $B\ge0$ be such that every coefficient of $P$ has norm at most $B$. Then for all $k,N\in\mathbb{N}$, the $k$-th coefficient of $P\cdot(1-X^{2+5N})(1-X^{3+5N})(1-X^{5+5N})$ has norm at most $8B$ (the factor expands into $8$ monomials with coefficients $\pm1$). This is a growth estimate in the formal-series Jacobi triple product development.
-- source:
--   Lean formalization (Xiang Huang) of Hei-Chi Chan, An Invitation to q-Series: From Jacobi's Triple Product Identity to Ramanujan's "Most Beautiful Identity" (World Scientific, 2011). Lean source: https://github.com/xiangyazi24/invitation-to-qseries-lean/blob/5df34b280b6a9c4a68ab09105b4e5d3c7bbe88d1/QseriesFormalization/Pending/JTP_FormalPS_Pentagonal.lean#L957-L979

import Definitions.hex_bf.hex_b9.Def_QseriesFormalization_DefCoreQSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Formal power-series shells for the mod-5 JTP pentagonal specialisations

This pending file isolates the formal objects for Hirschhorn's two
mod-5 Jacobi-triple-product specialisations.  The full analytic-to-formal
coefficient bridge is not asserted here; all declarations below are fully
proved.
-/

open QseriesFormalization
open QseriesFormalization.Pending
open QseriesFormalization.Pending.JTPFormalPSPentagonal

open Filter
open PowerSeries
open scoped Topology PowerSeries PowerSeries.WithPiTopology

/-! ## Formal AP products -/

/-! ## Formal bilateral series coefficients -/

/-! ## Bilateral theta analytic-to-formal bridge -/

/-! ## Analytic identities already closed in Chapter 4, in target exponent orientation -/

/-! ## Product-side analytic functions, with the puncture at `q = 0` filled -/

/-! ## Final uniqueness step, conditional on the product-coefficient Taylor bridge -/

/-! ### Product-coefficient finite partial bridges -/

theorem QseriesFormalization.Pending.JTPFormalPSPentagonal.norm_coeff_mul_pentagonalTripleFactor023PS_complex_le
    (P : ℂ⟦X⟧) (B : ℝ) (hB : 0 ≤ B)
    (hP : ∀ k : ℕ, ‖P.coeff k‖ ≤ B) (k N : ℕ) :
    ‖(P * pentagonalTripleFactor023PS ℂ N).coeff k‖ ≤ 8 * B := by sorry

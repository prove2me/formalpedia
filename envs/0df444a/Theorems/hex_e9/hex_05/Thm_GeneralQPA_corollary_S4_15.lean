-- Prove2me | Theorems.hex_e9.hex_05.Thm_GeneralQPA_corollary_S4_15
-- name    : GeneralQPA.corollary_S4_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:51.223757+00:00
-- url     : https://prove2.me/theorems/e9057b7b-0774-53cf-9595-e8efc0c3632d
-- title:
--   Corollary S4.15 (corrected: middle term $(1-t)^{\overline{\Delta}}/\Delta!$) — the full-removal product is $\delta_t$
-- statement:
--   Let $\Delta\ge1$ and let $t$ be an integer with $0\le t\le\Delta$. Then
--
--   $$\prod_{r=1}^{\Delta}\Big(1-\frac{t}{\Delta-r+1}\Big)=\prod_{q=1}^{\Delta}\Big(1-\frac tq\Big)=\frac{(1-t)^{\overline{\Delta}}}{\Delta!}=\delta_t,$$
--
--   where $x^{\overline{\Delta}}=x(x+1)\cdots(x+\Delta-1)$ and $\delta_t=1$ for $t=0$ and $0$ otherwise. These delta factors eliminate the edge variables of fully emptied overhangs in the extensive analysis.
--
--   **Formalization Note** The paper prints the middle term as $(-t)^{\overline{\Delta}}/\Delta!$, which vanishes at $t=0$ while the products equal $1$ there; the correct closed form is $(1-t)^{\overline{\Delta}}/\Delta!=\prod_{q=1}^{\Delta}(q-t)/q$.
--
--   Differences from the source:
--   - correction: (−t)^{\overline{∆}}/∆! as the middle closed form → (1 − t)^{\overline{∆}}/∆!; reason: the printed term is 0 at t = 0 where both products equal 1 (counterexample ∆ = 1, t = 0); (1 − t)(2 − t)⋯(∆ − t)/∆! = Π_q (1 − t/q) term by term, and the first and last equalities are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Corollary S4.15, p. 28 (PDF 44)

import Mathlib
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Corollary S4.15 (Vanishing product for full removal), PDF 44, **corrected**. For `∆ ≥ 1` and
an integer `0 ≤ t ≤ ∆`: `Π_{r=1}^{∆} (1 − t/(∆ − r + 1)) = Π_{q=1}^{∆} (1 − t/q) = (1 − t)^{\overline{∆}}/∆! = δ_t`.
The printed middle term `(−t)^{\overline{∆}}/∆!` is a typo (it vanishes at `t = 0`, where the
products equal `1`); see DISPROOF.md. -/
theorem corollary_S4_15 (Δ : ℕ) (hΔ : 1 ≤ Δ) (t : ℤ) (ht0 : 0 ≤ t) (htΔ : t ≤ Δ) :
    (∏ r ∈ Finset.Icc 1 Δ, (1 - (t : ℝ) / ((Δ : ℝ) - r + 1))) =
        ∏ q ∈ Finset.Icc 1 Δ, (1 - (t : ℝ) / q) ∧
      (∏ q ∈ Finset.Icc 1 Δ, (1 - (t : ℝ) / q)) = rising (1 - (t : ℝ)) Δ / (Nat.factorial Δ : ℝ) ∧
      rising (1 - (t : ℝ)) Δ / (Nat.factorial Δ : ℝ) = if t = 0 then 1 else 0 := by sorry

end GeneralQPA

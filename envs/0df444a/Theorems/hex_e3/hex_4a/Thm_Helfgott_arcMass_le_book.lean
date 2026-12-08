-- Prove2me | Theorems.hex_e3.hex_4a.Thm_Helfgott_arcMass_le_book
-- name    : Helfgott.arcMass_le_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T04:38:52.812619+00:00
-- url     : https://prove2.me/theorems/e34aab96-882c-5c70-adaf-a3e9125243f7
-- title:
--   Major-arc l2 mass bound on the arc family (book)
-- statement:
--   Assume $a$ is supported on primes $n>\sqrt{x}$ and $\sum_n|a_n|<\infty$. For $\delta_0\ge 1$, $Q_0\ge 1$ with $\delta_0Q_0^2\le x/2$, and a constant $C$ such that for every even $1\le q\le 2Q_0$ and every $1\le s\le 2Q_0/q$ one has $G_q(2Q_0/(sq))\le C\,G_q(2\sqrt{x/(2\delta_0)}/(sq))$, the sum over the arcs $\mathrm{arc}(q,b)$, $q\in Q_{\mathrm{set}}(Q_0)$, $b\in B_{\mathrm{set}}(q)$, of the $L^2$-mass $\int_{\mathrm{arc}(q,b)}|S(\alpha)|^2\,d\alpha$ is at most $C\sum_n|a_n|^2$.
-- source:
--   TernaryGoldbach/MinorArcs/LargeSieveProof.lean: Farc_le and prop_12_1_2 (arc-mass step only, after the covering)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem arcMass_le_book {x δ₀ C : ℝ} {Q₀ : ℕ} {a : ℕ → ℂ}
    (hprime : ∀ n, a n ≠ 0 → n.Prime ∧ √x < n) (hsummable : Summable fun n => ‖a n‖)
    (hδ₀ : 1 ≤ δ₀) (hQ₀ : 1 ≤ (Q₀ : ℝ)) (hx : δ₀ * (Q₀ : ℝ) ^ 2 ≤ x / 2)
    (hC : ∀ q : ℕ, 1 ≤ q → Even q → (q : ℝ) ≤ 2 * (Q₀ : ℝ) → ∀ s : ℝ, 1 ≤ s → s ≤ 2 * (Q₀ : ℝ) / q →
      Gq q (2 * (Q₀ : ℝ) / (s * q)) ≤ C * Gq q (2 * √(x / (2 * δ₀)) / (s * q))) :
    (∑ q ∈ Qset ((Q₀ : ℝ)), ∑ b ∈ Bset q,
        ∫ α in arc δ₀ ((Q₀ : ℝ)) x q b,
          ‖expSum (fun n => ((a n) : ℂ)) α‖ ^ 2 ∂AddCircle.haarAddCircle)
      ≤ C * ∑' n, ‖a n‖ ^ 2 := by sorry

end Helfgott

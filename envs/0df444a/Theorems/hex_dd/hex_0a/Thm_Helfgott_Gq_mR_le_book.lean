-- Prove2me | Theorems.hex_dd.hex_0a.Thm_Helfgott_Gq_mR_le_book
-- name    : Helfgott.Gq_mR_le_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T05:04:38.325139+00:00
-- url     : https://prove2.me/theorems/dd0a07a9-f7c0-5a75-b7fe-14714e88a0de
-- title:
--   Comparison of the Farey weights G_q at the active moduli m_R(beta)
-- statement:
--   Let $x>0$, $1\le Q_0\le Q$ and $C\ge 0$ satisfy $G_q(2Q_0/(sq))\le C\,G_q(2Q/(sq))$ for every even $q$ with $1\le q\le 2Q_0$ and every $1\le s\le 2Q_0/q$. Then for every $\beta$ and every $c\ge 1$, writing $m_R(\beta)$ for the largest $n\le 2R$ with $n|\beta|x<\delta_0R$ and $\tilde c$ for $c$ if $c$ is even and $2c$ otherwise, one has $G_{\tilde c}(\lfloor m_{Q_0}(\beta)/\tilde c\rfloor)\le C\,G_{\tilde c}(\lfloor m_Q(\beta)/\tilde c\rfloor)$.
-- source:
--   TernaryGoldbach/MinorArcs/LargeSieveProof.lean: Gq_mR_le

import Mathlib
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem Gq_mR_le_book {δ₀ Q₀ Q x β C : ℝ} (hx : 0 < x) (hQ₀ : 1 ≤ Q₀) (hQQ : Q₀ ≤ Q)
    (hC0 : 0 ≤ C)
    (hC : ∀ q : ℕ, 1 ≤ q → Even q → (q : ℝ) ≤ 2 * Q₀ → ∀ s : ℝ, 1 ≤ s → s ≤ 2 * Q₀ / q →
      Gq q (2 * Q₀ / (s * q)) ≤ C * Gq q (2 * Q / (s * q))) (c : ℕ) (hc : 1 ≤ c) :
    Gq (qt c) ((mR δ₀ Q₀ x β : ℕ) / qt c) ≤ C * Gq (qt c) ((mR δ₀ Q x β : ℕ) / qt c) := by sorry

end Helfgott

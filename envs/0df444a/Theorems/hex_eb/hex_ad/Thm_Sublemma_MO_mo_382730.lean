-- Prove2me | Theorems.hex_eb.hex_ad.Thm_Sublemma_MO_mo_382730
-- name    : Sublemma.MO.mo_382730
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:45.521471+00:00
-- url     : https://prove2.me/theorems/ebad0dae-d5ec-5155-ad99-5e25712b91fc
-- title:
--   Sublemma.MO.mo_382730
-- statement:
--   Source: https://mathoverflow.net/questions/382730.
--   An explicit linear bound improves the proposed bound of order N^(α+ε)
--   for every 1 < α < 2. Bounding every finite set of solutions is equivalent
--   to bounding the total number of solutions.
-- source:
--   https://mathoverflow.net/questions/382730.

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_382730 : ∀ (N a b : ℕ) (α : ℝ), 0 < N → 1 < α → α < 2 →
    (N : ℝ)/2 < a+b → a+b < 2*N →
    ∀ S : Finset (ℕ × ℕ), (∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧
      |(p.1:ℝ)^2 + (p.2:ℝ)^2 - ((a:ℝ)^2 + (b:ℝ)^2)| < (N:ℝ)^α ∧
      |(p.1:ℝ)^3 + (p.2:ℝ)^3 - ((a:ℝ)^3 + (b:ℝ)^3)| < (N:ℝ)^α) →
    S.card ≤ 2304*N := by sorry
end Sublemma.MO

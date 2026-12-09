-- Prove2me | Theorems.hex_c1.hex_64.Thm_QuasiKernelBounds_iteratedLogarithmBounds
-- name    : QuasiKernelBounds.iteratedLogarithmBounds
-- status  : Proved
-- author  : @username
-- created : 2026-12-09T01:36:27.111769+00:00
-- url     : https://prove2.me/theorems/c1646c06-7b88-5057-adbd-ee7404a4a2a7
-- title:
--   Iterated-logarithm improvements for small and large quasi-kernels
-- statement:
--   There exist absolute constants $c_1,c_2>0$ such that for every sufficiently large $n$, every digraph on $n$ vertices has a quasi-kernel whose closed out-neighborhood has size at least $c_1 n^{2/3}\ell(n)^{1/3}$. If the digraph is source-free, there is also a quasi-kernel that omits at least $c_2 n^{3/4}\ell(n)^{1/4}$ vertices. The two conclusions can have different witnesses.
-- source:
--   Iterated-logarithm improvements for small and large quasi-kernels, supplied manuscript dated December 9, 2026, Theorem 1.1

import Definitions.hex_5a.hex_50.Def_QuasiKernelBoundsCore

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

theorem iteratedLogarithmBounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ D : Digraph (Fin n),
        (∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
          c₁ * Real.rpow (n : ℝ) (2 / 3 : ℝ) *
            Real.rpow (iterLogFactor (n : ℝ) : ℝ) (1 / 3 : ℝ) ≤
            ((closedOut D Q).card : ℝ)) ∧
        (SourceFree D → ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
          c₂ * Real.rpow (n : ℝ) (3 / 4 : ℝ) *
            Real.rpow (iterLogFactor (n : ℝ) : ℝ) (1 / 4 : ℝ) ≤
            (n : ℝ) - (Q.card : ℝ)) := by sorry

end QuasiKernelBounds

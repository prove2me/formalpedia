-- Prove2me | Theorems.hex_1e.hex_f2.Thm_QuasiKernelBounds_eligiblePool
-- name    : QuasiKernelBounds.eligiblePool
-- status  : Proved
-- author  : @username
-- created : 2026-12-09T01:36:09.455954+00:00
-- url     : https://prove2.me/theorems/1ef2c7b0-66fa-5f40-a0c6-b3741598e64a
-- title:
--   One-step coverage in a pool of eligible vertices
-- statement:
--   There are absolute constants $b_0$ and $\kappa>0$. In an oriented graph $D$, suppose $X$ contains every vertex that belongs to some quasi-kernel and every vertex of $X$ has at most $b\ge b_0$ outgoing neighbors in $X$. Then a quasi-kernel covers at least $|X|\sqrt{\kappa\ell(b)/b}$ vertices of $X$ in one step.
-- source:
--   Iterated-logarithm improvements for small and large quasi-kernels, supplied manuscript dated December 9, 2026, Lemma 2.1

import Definitions.hex_5a.hex_50.Def_QuasiKernelBoundsCore

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

theorem eligiblePool :
    ∃ b₀ : ℕ, ∃ κ : ℝ, 0 < κ ∧
      ∀ (n : ℕ) (D : Digraph (Fin n)), IsOriented D →
        ∀ (X : Finset (Fin n)), (∀ x, Eligible D x → x ∈ X) →
          ∀ (b : ℕ), b₀ ≤ b →
            (∀ x ∈ X, (outNeighborsWithin D X x).card ≤ b) →
            ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
              (X.card : ℝ) * Real.sqrt (κ * (iterLogFactor (b : ℝ) : ℝ) / (b : ℝ)) ≤
                (((closedOut D Q) ∩ X).card : ℝ) := by sorry

end QuasiKernelBounds

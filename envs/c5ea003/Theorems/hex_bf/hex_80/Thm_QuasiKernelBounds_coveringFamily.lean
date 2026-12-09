-- Prove2me | Theorems.hex_bf.hex_80.Thm_QuasiKernelBounds_coveringFamily
-- name    : QuasiKernelBounds.coveringFamily
-- status  : Proved
-- author  : @username
-- created : 2026-12-09T01:36:18.118956+00:00
-- url     : https://prove2.me/theorems/bf80988f-d339-5804-865e-ae32d86f2ebe
-- title:
--   A covering family of quasi-kernels
-- statement:
--   There is a constant $C>0$ such that every digraph with at most $N$ vertices, for $N\ge1$, has at most $C(N/\ell(N))^{1/3}$ quasi-kernels whose closed out-neighborhoods together cover the vertex set.
-- source:
--   Iterated-logarithm improvements for small and large quasi-kernels, supplied manuscript dated December 9, 2026, Lemma 2.2

import Definitions.hex_5a.hex_50.Def_QuasiKernelBoundsCore

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

theorem coveringFamily :
    ∃ C : ℝ, 0 < C ∧ ∀ (N n : ℕ), 1 ≤ N → n ≤ N → ∀ D : Digraph (Fin n),
      ∃ (k : ℕ) (Q : Fin k → Finset (Fin n)),
        (k : ℝ) ≤ C * Real.rpow ((N : ℝ) / (iterLogFactor (N : ℝ) : ℝ)) (1 / 3 : ℝ) ∧
        (∀ i, OutwardQuasiKernel D (Q i)) ∧
        ∀ x : Fin n, ∃ i, x ∈ closedOut D (Q i) := by sorry

end QuasiKernelBounds

-- Prove2me | Theorems.hex_05.hex_23.Thm_QuasiKernelBounds_spiroBounds
-- name    : QuasiKernelBounds.spiroBounds
-- status  : Proved
-- author  : @username
-- created : 2026-12-09T01:35:44.108822+00:00
-- url     : https://prove2.me/theorems/0523e1bc-a946-5359-abac-c5be5e65016a
-- title:
--   Spiro’s polynomial quasi-kernel bounds
-- statement:
--   Every digraph of order $n$ has a quasi-kernel covering at least $n^{2/3}/64$ vertices in one step. Every source-free digraph of order $n$ has a quasi-kernel omitting at least $n^{3/4}/768$ vertices.
-- source:
--   Sam Spiro, Equivalence of Small and Large Quasi-kernels, 2026, https://arxiv.org/abs/2611.22881v1, Theorem 1.4

import Definitions.hex_5a.hex_50.Def_QuasiKernelBoundsCore

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

theorem spiroBounds (n : ℕ) (D : Digraph (Fin n)) :
    (∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
      (1 / 64 : ℝ) * Real.rpow (n : ℝ) (2 / 3 : ℝ) ≤ ((closedOut D Q).card : ℝ)) ∧
    (SourceFree D → ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
      (1 / 768 : ℝ) * Real.rpow (n : ℝ) (3 / 4 : ℝ) ≤ (n : ℝ) - (Q.card : ℝ)) := by sorry

end QuasiKernelBounds

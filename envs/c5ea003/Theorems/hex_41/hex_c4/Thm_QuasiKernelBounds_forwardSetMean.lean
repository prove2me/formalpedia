-- Prove2me | Theorems.hex_41.hex_c4.Thm_QuasiKernelBounds_forwardSetMean
-- name    : QuasiKernelBounds.forwardSetMean
-- status  : Proved
-- author  : @username
-- created : 2026-12-09T01:36:00.196222+00:00
-- url     : https://prove2.me/theorems/41c4155f-f081-5afc-bd90-a81a07f988f1
-- title:
--   An iterated-logarithm bound for forward sets
-- statement:
--   There are constants $c,d_0>0$ such that, for each nonempty properly labeled oriented graph of order $n$ and every upper bound $b\ge d_0$ on its mean underlying degree, the mean maximum forward-set size over a uniform order of its labels is at least $cn\ell(b)/b$. There is also an induced acyclic set of at least that size.
-- source:
--   Iterated-logarithm improvements for small and large quasi-kernels, supplied manuscript dated December 9, 2026, Theorem 4.1

import Definitions.hex_5b.hex_14.Def_QuasiKernelBoundsForward

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

/-- The manuscript's forward-set bound for a supplied upper bound on the mean degree. -/
theorem forwardSetMean :
    ∃ c d₀ : ℝ, 0 < c ∧ 0 < d₀ ∧
      ∀ (n k : ℕ) (D : Digraph (Fin n)) (label : Fin n → Fin k),
        0 < n → IsOriented D → ProperLabeling D label → Function.Surjective label →
        ∀ b : ℝ, d₀ ≤ b → meanUnderlyingDegree D ≤ b →
          c * (n : ℝ) * (iterLogFactor b : ℝ) / b ≤ meanForwardSet D label ∧
            ∃ S : Finset (Fin n), InducedAcyclic D S ∧
              c * (n : ℝ) * (iterLogFactor b : ℝ) / b ≤ (S.card : ℝ) := by sorry

end QuasiKernelBounds

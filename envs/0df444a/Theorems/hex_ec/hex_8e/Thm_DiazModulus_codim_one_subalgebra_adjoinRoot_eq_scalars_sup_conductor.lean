-- Prove2me | Theorems.hex_ec.hex_8e.Thm_DiazModulus_codim_one_subalgebra_adjoinRoot_eq_scalars_sup_conductor
-- name    : DiazModulus.codim_one_subalgebra_adjoinRoot_eq_scalars_sup_conductor
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:23:36.725707+00:00
-- url     : https://prove2.me/theorems/ec8e9b72-2ece-53f7-b142-4d0e17dcf4ea
-- title:
--   A subalgebra B of codimension one in k[X]/(w) is k + π₀·k[X]/(w) for a divisor π₀ of w of degree 2, the conductor
-- statement:
--   For $w \ne 0$, $A = k[X]/(w)$ and $\bar u$ is the class of $u \in k[X]$. Let $k$ be a field, $w \in k[X]$ nonzero, and $B \subseteq A$ a $k$-subalgebra with $\dim A = \dim B + 1$. Then there is $\pi_0 \in k[X]$ with $\pi_0 \mid w$ and $\deg \pi_0 = 2$ such that $B = \{c + \bar\pi_0 y : c \in k,\ y \in A\}$.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), Step 7 (B = k ⊕ 𝔠 with conductor 𝔠 = π₀A, π₀ | w of degree 2). Standard commutative algebra. Proved from DiazModulus.finrank_adjoinRoot_eq_natDegree and DiazModulus.exists_algHom_of_mul_sub_smul_mem. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Step 7: a subalgebra of codimension 1 in `k[X]/(w)` is `k ⊕ π₀A` with `π₀ ∣ w`,
`deg π₀ = 2` (`π₀A` is the conductor). -/
theorem codim_one_subalgebra_adjoinRoot_eq_scalars_sup_conductor {k : Type*} [Field k] (w : k[X]) (hw : w ≠ 0) (B : Subalgebra k (AdjoinRoot w))
    (hB : Module.finrank k (AdjoinRoot w) = Module.finrank k B + 1) :
    ∃ π₀ : k[X], π₀ ∣ w ∧ π₀.natDegree = 2 ∧ ∀ x : AdjoinRoot w, x ∈ B ↔
      ∃ (c : k) (y : AdjoinRoot w), x = algebraMap k (AdjoinRoot w) c + AdjoinRoot.mk w π₀ * y := by
  sorry

end DiazModulus

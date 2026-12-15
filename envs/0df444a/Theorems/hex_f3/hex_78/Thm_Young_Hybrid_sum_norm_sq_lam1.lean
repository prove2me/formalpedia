-- Prove2me | Theorems.hex_f3.hex_78.Thm_Young_Hybrid_sum_norm_sq_lam1
-- name    : Young.Hybrid.sum_norm_sq_lam1
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:22.46527+00:00
-- url     : https://prove2.me/theorems/f3783670-2746-50cf-ad8e-befd6a263038
-- title:
--   Expanding by orthogonality of characters
-- statement:
--   **Expanding by orthogonality**: $\sum _{\psi  mod m} |\sum  \alpha  \lambda _{\psi ,t}|^2 = \varphi (m) \sum _{x, y} 1[(a_2b_1, m) = 1, a_1b_2 ≡ a_2b_1] \alpha _x \bar \alpha _y (a_1b_2/(a_2b_1))^{it}$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Orthogonality`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Orthogonality.lean#L74-L106

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.sum_norm_sq_lam1 {m : ℕ} [NeZero m] (N t : ℝ) (α : ℕ × ℕ → ℂ) :
    ((∑ ψ : DirichletCharacter ℂ m, ‖∑ x ∈ pairs N, α x * lam1 ψ t x‖ ^ 2 : ℝ) : ℂ) =
      (m.totient : ℂ) * ∑ x ∈ pairs N, ∑ y ∈ pairs N,
        if Nat.Coprime (y.1 * x.2) m ∧ ((x.1 * y.2 : ℕ) : ZMod m) = (y.1 * x.2 : ℕ) then
          α x * (starRingEnd ℂ) (α y) *
            Complex.exp ((t * (Real.log (x.1 * y.2 : ℕ) - Real.log (y.1 * x.2 : ℕ)) : ℝ) *
              Complex.I)
        else 0 := by sorry

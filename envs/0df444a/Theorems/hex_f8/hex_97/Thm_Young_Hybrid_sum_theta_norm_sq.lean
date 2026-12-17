-- Prove2me | Theorems.hex_f8.hex_97.Thm_Young_Hybrid_sum_theta_norm_sq
-- name    : Young.Hybrid.sum_theta_norm_sq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:58.192629+00:00
-- url     : https://prove2.me/theorems/f8976b11-48e0-54a0-b48a-e3645222da14
-- title:
--   The theta-sum
-- statement:
--   **The $\theta $-sum**: orthogonality mod $A$ with the coefficients $\alpha _x \chi (x_1) \bar \chi (x_2)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Prop53Chars`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Prop53Chars.lean#L137-L155

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.sum_theta_norm_sq {m A B : ℕ} [NeZero A] (h : A * B = m) (χ : DirichletCharacter ℂ B)
    (N t : ℝ) (α : ℕ × ℕ → ℂ) :
    ((∑ θ : DirichletCharacter ℂ A,
        ‖∑ p ∈ pairs N, α p * lam1 (castChar h (prodChar θ χ)) t p‖ ^ 2 : ℝ) : ℂ) =
      (A.totient : ℂ) * ∑ x ∈ pairs N, ∑ y ∈ pairs N,
        if Nat.Coprime (y.1 * x.2) A ∧ ((x.1 * y.2 : ℕ) : ZMod A) = (y.1 * x.2 : ℕ) then
          (α x * (χ x.1 * conj (χ x.2))) * conj (α y * (χ y.1 * conj (χ y.2))) *
            Complex.exp ((t * (Real.log (x.1 * y.2 : ℕ) - Real.log (y.1 * x.2 : ℕ)) : ℝ) *
              Complex.I)
        else 0 := by sorry

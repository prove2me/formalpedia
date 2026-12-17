-- Prove2me | Theorems.hex_f2.hex_83.Thm_Young_Hybrid_sum_small_eq
-- name    : Young.Hybrid.sum_small_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:52:24.406601+00:00
-- url     : https://prove2.me/theorems/f28306c2-d202-51fb-a1f8-89ce3fa41127
-- title:
--   The characters of S_{<=Y}
-- statement:
--   **The characters of $S_{\le Y}$**: for $q, k \ge  1$, $\sum _{\psi  mod qk, size \psi  \le  Y} F(\psi ) = \sum _{\theta  mod r_k k} \sum _{q'* \mid  q'} \sum *_{\chi * mod q'*} 1[q'* r_k \le  Y] F(\theta  \chi *)$, where $\chi *$ is lifted to level $q'$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Prop53Chars`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Prop53Chars.lean#L109-L129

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
import Theorems.hex_61.hex_0d.Thm_Young_Hybrid_kPart_mul_mul_kCompl
import Theorems.hex_85.hex_e8.Thm_Young_Hybrid_kPart_pos
import Mathlib

open Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.sum_small_eq {q k : ℕ} (hq : q ≠ 0) (hk : k ≠ 0) (Y : ℝ) {β : Type*} [AddCommMonoid β]
    (F : DirichletCharacter ℂ (q * k) → β) :
    haveI : NeZero (kPart q k * k) := ⟨mul_ne_zero (kPart_pos q k).ne' hk⟩
    ∑ ψ with (charSize ψ : ℝ) ≤ Y, F ψ =
      ∑ θ : DirichletCharacter ℂ (kPart q k * k), ∑ x ∈ primSigma (kCompl q k),
        if ((x.1 * kPart q k : ℕ) : ℝ) ≤ Y then
          F (castChar (kPart_mul_mul_kCompl hq k) (prodChar θ (liftChar (kCompl q k) x)))
        else 0 := by sorry

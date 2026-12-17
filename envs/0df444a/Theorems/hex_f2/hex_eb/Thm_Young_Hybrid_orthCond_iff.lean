-- Prove2me | Theorems.hex_f2.hex_eb.Thm_Young_Hybrid_orthCond_iff
-- name    : Young.Hybrid.orthCond_iff
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:53.502892+00:00
-- url     : https://prove2.me/theorems/f2ebb59d-f56c-5f9c-93d4-bf699b0a004f
-- title:
--   For u = a1b2 > v = a2b1 with g = (u, v), m1 = u/g, m2 = v/g, the orthogonality condition mod qk is (g, q)...
-- statement:
--   For $u = a_1b_2 > v = a_2b_1$ with $g = (u, v)$, $m_1 = u/g$, $m_2 = v/g$, the orthogonality condition mod $qk$ is $(g, q) = 1 \wedge  qk \mid  m_1 - m_2$, provided $(g, k) = 1$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SInfty`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SInfty.lean#L418-L444

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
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
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid

theorem Young.Hybrid.orthCond_iff {k q : ℕ} {x y : ℕ × ℕ} (hv : 0 < y.1 * x.2) (huv : y.1 * x.2 < x.1 * y.2)
    (hgk : Nat.Coprime (Nat.gcd (x.1 * y.2) (y.1 * x.2)) k) :
    orthCond (q * k) x y ↔
      Nat.Coprime (Nat.gcd (x.1 * y.2) (y.1 * x.2)) q ∧
        q * k ∣ (x.1 * y.2) / Nat.gcd (x.1 * y.2) (y.1 * x.2) -
          (y.1 * x.2) / Nat.gcd (x.1 * y.2) (y.1 * x.2) := by sorry

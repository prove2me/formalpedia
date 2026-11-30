-- Prove2me | Theorems.hex_e2.hex_e4.Thm_SparseRatInterp_lemma_2_4
-- name    : SparseRatInterp.lemma_2_4
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-28T00:41:35.508271+00:00
-- url     : https://prove2.me/theorems/e2e441a0-184c-420d-a645-b6bc37f7848f
-- title:
--   Lemma 2.4 — dense multivariate interpolation from a blackbox in $\mathrm{poly}((d+1)^n)$ operations
-- statement:
--   There is a deterministic algorithm that, given blackbox access to an $n$-variate polynomial $f\in K[x]$ of total degree at most $d$, returns its monomial representation in time $\mathrm{poly}((d+1)^n)$.
--
--   **Formalization Note** The algorithm is one program of the unit-cost algebraic RAM with blackbox queries (`BInstr`), chosen together with the constant $C$ before all other data; the step bound is $C((d+1)^n+n+2)^C$, the field has more than $d$ elements (or is infinite), and no factorization call is made. The inputs are the numbers $n,d$; the output polynomial is stored at the address in word cell $0$.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Lemma 2.4, p. 7

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_76.hex_78.Def_SparseLowFactors_BoundedDeg_Machine
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem lemma_2_4 :
    ∃ C : ℕ, ∃ P : List BInstr,
    ∀ (K : Type) [Field K] (n d : ℕ),
      (Infinite K ∨ d < Nat.card K) →
      ∀ w : ℕ, C * Nat.log 2 ((d + 1) ^ n + n + 2) ≤ w →
      ∀ (fac : FactorOracle K) (e : ℕ → K), EnumOK e →
      ∀ f : MvPolynomial (Fin n) K, f.totalDegree ≤ d →
      ∃ (T : ℕ) (res : BResult K w),
        brun P fac e (polyBox fun _ : Fin 1 => f) T
          (loadWords w [(n : ℤ), (d : ℤ)]) (loadFields ([] : List K)) = some res ∧
        T ≤ C * ((d + 1) ^ n + n + 2) ^ C ∧
        res.facCalls = 0 ∧
        decodePoly n res.wm res.fm (outPtr res.wm) = f := by sorry

end SparseRatInterp

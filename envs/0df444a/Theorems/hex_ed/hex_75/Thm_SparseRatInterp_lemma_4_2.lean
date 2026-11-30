-- Prove2me | Theorems.hex_ed.hex_75.Thm_SparseRatInterp_lemma_4_2
-- name    : SparseRatInterp.lemma_4_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-28T02:11:11.660416+00:00
-- url     : https://prove2.me/theorems/ed7565ab-c55b-4144-b80d-b916e7a04676
-- title:
--   Lemma 4.2 (local denominator reconstruction) — from blackboxes for $A_j/Q$, a $C$ with $Q=h(t)\,C(t,u)$ in $\mathrm{poly}(N,\delta)$ operations
-- statement:
--   Let $t=(t_1,\dots,t_k)$, where $k$ is constant, and let $A_1,\dots,A_N,Q\in F[t,u]$ have total degree at most $\delta$, with $Q\ne0$ and $\gcd(A_1,\dots,A_N,Q)=1$ in $F(t)[u]$. Given blackbox access to $A_1/Q,\dots,A_N/Q$, one can compute a non-zero polynomial $C\in F[t,u]$ of total degree at most $\delta$ such that
--
--   $$
--   Q(t,u)=h(t)\,C(t,u)\quad\text{for some non-zero }h\in F[t].
--   $$
--
--   The running time is $\mathrm{poly}(N,\delta)$ field operations and blackbox queries, with the exponent depending on $k$.
--
--   **Formalization Note** For every $k$ there are a constant and a program of the unit-cost algebraic RAM with blackbox queries; the step bound is $C_k(N+\delta+2)^{C_k}$. $F[t,u]$ is `MvPolynomial (Fin (k+1)) K` with $u$ the variable $0$ (`finSuccEquiv`). The field has more than $3\delta$ elements or is infinite, and no factorization call is made. The inputs are $N,\delta$; the output $C$ is stored at the address in word cell $0$.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Lemma 4.2, p. 13

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_76.hex_78.Def_SparseLowFactors_BoundedDeg_Machine
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem lemma_4_2 (k : ℕ) :
    ∃ C : ℕ, ∃ P : List BInstr,
    ∀ (K : Type) [Field K] (N δ : ℕ),
      (Infinite K ∨ 3 * δ < Nat.card K) →
      ∀ w : ℕ, C * Nat.log 2 (N + δ + 2) ≤ w →
      ∀ (fac : FactorOracle K) (e : ℕ → K), EnumOK e →
      ∀ (A : Fin N → MvPolynomial (Fin (k + 1)) K) (Q : MvPolynomial (Fin (k + 1)) K),
        (∀ j, (A j).totalDegree ≤ δ) → Q.totalDegree ≤ δ → Q ≠ 0 →
        JointCoprime
          ((finSuccEquiv K k Q).map
            (algebraMap (MvPolynomial (Fin k) K) (FractionRing (MvPolynomial (Fin k) K))))
          (fun j => (finSuccEquiv K k (A j)).map
            (algebraMap (MvPolynomial (Fin k) K) (FractionRing (MvPolynomial (Fin k) K)))) →
      ∃ (T : ℕ) (res : BResult K w),
        brun P fac e (fracBox A Q) T
          (loadWords w [(N : ℤ), (δ : ℤ)]) (loadFields ([] : List K)) = some res ∧
        T ≤ C * (N + δ + 2) ^ C ∧
        res.facCalls = 0 ∧
        ∃ Cp : MvPolynomial (Fin (k + 1)) K,
          decodePoly (k + 1) res.wm res.fm (outPtr res.wm) = Cp ∧
          Cp ≠ 0 ∧ Cp.totalDegree ≤ δ ∧
          ∃ h : MvPolynomial (Fin k) K, h ≠ 0 ∧
            finSuccEquiv K k Q = Polynomial.C h * finSuccEquiv K k Cp := by sorry

end SparseRatInterp

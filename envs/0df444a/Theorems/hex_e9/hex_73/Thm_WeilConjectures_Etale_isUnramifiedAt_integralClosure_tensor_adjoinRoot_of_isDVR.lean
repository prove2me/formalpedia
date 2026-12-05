-- Prove2me | Theorems.hex_e9.hex_73.Thm_WeilConjectures_Etale_isUnramifiedAt_integralClosure_tensor_adjoinRoot_of_isDVR
-- name    : WeilConjectures.Etale.isUnramifiedAt_integralClosure_tensor_adjoinRoot_of_isDVR
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:01.052547+00:00
-- url     : https://prove2.me/theorems/e973c437-0b3c-5e5a-8f28-85e7106d8ffb
-- title:
--   Unramifiedness after adjoining an n-th root, at primes over a discrete valuation
-- statement:
--   Let $R$ be a domain, $\pi\in R$, $E$ a domain integral over $R[1/\pi]$ (injectively), $K=\operatorname{Frac}R$, $L=\operatorname{Frac}E$ Galois over $K$ with group of order $n$ invertible in $R$, and $R_1=R[x]/(x^n-\pi)$. Let $B_1$ be the integral closure of $R_1$ in $R_1\otimes_RE$ and $\mathfrak Q$ a prime of $B_1$ over a prime $\mathfrak p$ of $R$ with $R_{\mathfrak p}$ a discrete valuation ring with uniformizer $\pi$. Then $B_1$ is unramified over $R_1$ at $\mathfrak Q$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.2 (special case of Abhyankar's lemma) and its proof, pp. 60–61 (PDF pp. 65–66). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open Polynomial TensorProduct

theorem WeilConjectures.Etale.isUnramifiedAt_integralClosure_tensor_adjoinRoot_of_isDVR
    {R Rπ E K L : Type*} [CommRing R] [IsDomain R] (π : R) [CommRing Rπ] [Algebra R Rπ]
    [IsLocalization.Away π Rπ] [CommRing E] [IsDomain E] [Algebra R E] [Algebra Rπ E]
    [IsScalarTower R Rπ E] [Algebra.IsIntegral Rπ E] (hinj : Function.Injective (algebraMap Rπ E))
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra E L] [IsFractionRing E L]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R E L]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G L] [IsGaloisGroup G K L]
    (n : ℕ) (hG : Nat.card G = n) (hn : IsUnit (n : R)) (p : R[X]) (hp : p = X ^ n - C π)
    (Q : Ideal (integralClosure (AdjoinRoot p) (AdjoinRoot p ⊗[R] E))) [Q.IsPrime]
    (𝔭 : Ideal R) [𝔭.IsPrime]
    (h𝔭 : (Q.comap (algebraMap (AdjoinRoot p) _)).comap (algebraMap R (AdjoinRoot p)) = 𝔭)
    [IsDiscreteValuationRing (Localization.AtPrime 𝔭)]
    (hπ : Irreducible (algebraMap R (Localization.AtPrime 𝔭) π)) :
    Algebra.IsUnramifiedAt (AdjoinRoot p) Q := by sorry

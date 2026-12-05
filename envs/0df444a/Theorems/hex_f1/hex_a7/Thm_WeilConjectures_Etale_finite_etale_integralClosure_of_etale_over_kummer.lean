-- Prove2me | Theorems.hex_f1.hex_a7.Thm_WeilConjectures_Etale_finite_etale_integralClosure_of_etale_over_kummer
-- name    : WeilConjectures.Etale.finite_etale_integralClosure_of_etale_over_kummer
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:12:01.647136+00:00
-- url     : https://prove2.me/theorems/f1a72965-84e7-5122-95ea-5a908e07dd63
-- title:
--   Abhyankar's lemma after an étale base change of the root extension
-- statement:
--   For a ring $A$ with maximal ideal $\mathfrak m_A$, $A\{t\}$ (Lean `THens A (maximalIdeal A)`) is the henselization of the pair $(A[t],\mathfrak m_A[t]+(t))$. Let $A$ be a noetherian integrally closed henselian local domain, $\mathfrak p$ a prime, $\pi\in\mathfrak p$ is nonzero with $\mathfrak pA_{\mathfrak p}=\pi A_{\mathfrak p}$, $n$ invertible in $A$, $R$ the localization of $A\{t\}$ at the image of $A\setminus\mathfrak p$, $\varpi$ the image of $\pi$ in $R$, $R_1=R[x]/(x^n-\varpi)$, and $E$ a domain finite étale over $R[1/\varpi]$ whose fraction field is Galois over $\operatorname{Frac}R$ with group of order $n$. Let $T$ be étale over $R_1$ and $Y=T\otimes_RE$. Then the integral closure of $T$ in $Y$ is finite and étale over $T$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.2 (special case of Abhyankar's lemma) and its proof, pp. 60–61 (PDF pp. 65–66). Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 147.2 (tag 03GE), p. 396. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing TensorProduct
open WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.finite_etale_integralClosure_of_etale_over_kummer
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [HenselianLocalRing A] (p : Ideal A) [p.IsPrime] (π : A) (hπ0 : π ≠ 0) (hπp : π ∈ p)
    (hπ : ∀ a ∈ p, ∃ s, s ∉ p ∧ s * a ∈ Ideal.span {π}) (n : ℕ) (hn : IsUnit (n : A))
    (R : Type) [CommRing R] [Algebra (THens A (maximalIdeal A)) R]
    [IsLocalization (p.primeCompl.map (tBase A (maximalIdeal A))) R]
    (ϖ : R) (hϖ : ϖ = algebraMap (THens A (maximalIdeal A)) R (tBase A (maximalIdeal A) π))
    (f : R[X]) (hf : f = X ^ n - C ϖ)
    (Rπ E K L G : Type) [CommRing Rπ] [Algebra R Rπ] [IsLocalization.Away ϖ Rπ]
    [CommRing E] [IsDomain E] [Algebra R E] [Algebra Rπ E] [IsScalarTower R Rπ E]
    [Module.Finite Rπ E] [Algebra.Etale Rπ E]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra E L] [IsFractionRing E L]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R E L]
    [Group G] [Finite G] [MulSemiringAction G L] [IsGaloisGroup G K L] (hG : Nat.card G = n)
    (T : Type) [CommRing T] [Algebra (AdjoinRoot f) T] [Algebra.Etale (AdjoinRoot f) T]
    [Algebra R T] [IsScalarTower R (AdjoinRoot f) T]
    (Y : Type) [CommRing Y] [Algebra T Y] [Algebra R Y] [Algebra E Y] [IsScalarTower R T Y]
    [IsScalarTower R E Y] [Algebra.IsPushout R T E Y] :
    Module.Finite T (integralClosure T Y) ∧ Algebra.Etale T (integralClosure T Y) := by sorry

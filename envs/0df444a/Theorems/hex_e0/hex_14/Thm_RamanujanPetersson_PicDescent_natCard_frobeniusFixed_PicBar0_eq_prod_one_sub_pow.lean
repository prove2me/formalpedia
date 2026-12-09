-- Prove2me | Theorems.hex_e0.hex_14.Thm_RamanujanPetersson_PicDescent_natCard_frobeniusFixed_PicBar0_eq_prod_one_sub_pow
-- name    : RamanujanPetersson.PicDescent.natCard_frobeniusFixed_PicBar0_eq_prod_one_sub_pow
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T14:26:56.353547+00:00
-- url     : https://prove2.me/theorems/e014c289-ea2b-5afb-9926-c845f9c7f9f3
-- title:
--   Class numbers of the constant field extensions of a curve over $\mathbb F_q$: $\#\mathrm{Pic}^0(\bar X)^{\pi^m} = L_m(1) = \prod_i (1 - \omega_i^m)$
-- statement:
--   Let $\mathbb F_q$ be a finite field with $q$ elements and let $F/\mathbb F_q$ be a function field in one variable (a finite separable extension of $\mathbb F_q(x)$) whose full constant field (the algebraic closure of $\mathbb F_q$ in $F$) is $\mathbb F_q$; let $X$ be the corresponding smooth projective curve, $g$ its genus, and $N_k = \#X(\mathbb F_{q^k}) = \sum_{\deg P \mid k} \deg P$ (sum over the places $P$ of $F$). Let $\Omega$ be an algebraically closed field containing $F$. For $n \ge 1$ let $L_n \subseteq \Omega$ be the field with $q^n$ elements and $F_n = F L_n \subseteq \Omega$ the constant field extension of degree $n$ (the function field of $X_n = X \otimes \mathbb F_{q^n}$). Let $\mathrm{Pic}(\bar X) = \varinjlim_j \mathrm{Pic}(F_{(j+1)!})$ (direct limit along the conorm maps), $\mathrm{Pic}^0(\bar X)$ its subgroup of degree zero, and $\pi$ the arithmetic Frobenius of $\mathrm{Pic}(\bar X)$ (induced by $c \mapsto c^q$ on the constants).
--
--   Then there is a multiset $\{\omega_1, \dots, \omega_r\}$ of complex numbers with $r \le 2g$ and $|\omega_i| \le \sqrt q$ for all $i$, such that
--   $$
--   N_k = 1 + q^k - \sum_{i=1}^{r} \omega_i^k \quad \text{for all } k \ge 1,
--   $$
--   and for every $m \ge 1$ the group $\mathrm{Pic}^0(\bar X)^{\pi^m}$ of $\pi^m$-fixed degree-zero divisor classes is finite, of order
--   $$
--   \#\,\mathrm{Pic}^0(\bar X)^{\pi^m} = \prod_{i=1}^{r} (1 - \omega_i^m).
--   $$
--
--   Since $\mathrm{Pic}^0(\bar X)^{\pi^m} \cong \mathrm{Pic}^0(X_m)$ (Galois descent of divisor classes), this is the class number formula $h_m = \#\mathrm{Pic}^0(X_m) = L_m(1)$ for all constant field extensions at once, where $L_m(t) = \prod_i (1 - \omega_i^m t)$ is the $L$-polynomial of $F_m$ (the numerator of its zeta function $Z_m(t) = L_m(t)/((1-t)(1-q^m t))$); the $\omega_i$ are the reciprocal roots of the $L$-polynomial of $F$, and $|\omega_i| \le \sqrt q$ is the Riemann hypothesis for $X$. The $\omega_i$ are determined (up to zeros, which do not change the product) by the numbers $N_k$.
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_F2_038`, file 038 of the flat Ramanujan-Petersson curve library (its import closure is `RPLib_F2_*`; all definitions and proofs there are sorry-free and use only the standard axioms). The hypotheses are Mathlib's `FunctionField Fq F` with `Algebra.IsSeparable (RatFunc Fq) F` and the scalar towers $\mathbb F_q \subseteq \mathbb F_q[X] \subseteq \mathbb F_q(X) \subseteq F$; `DecidableEq (RatFunc Fq)` is a technical instance; `hk : constField Fq F = ⊥` says that the full constant field `Places.constField Fq F = algebraicClosure Fq F` is $\mathbb F_q$. `genusF Fq F` is the genus $g$ of the library's Riemann-Roch data of $F$: $g = \dim_{\mathbb F_q} \mathbb A_F / (\mathbb A_F(0) + F)$ for the repartitions (adeles) $\mathbb A_F$ over the places of $F$ (the height-one primes of the integral closures of $\mathbb F_q[x]$ and of $\mathbb F_q[1/x]_{(1/x)}$ in $F$). `numPoints Fq F k` is $N_k = \sum_{P,\ \deg P \mid k} \deg P$ over these places (for $k \ge 1$). `PicBar Ω hk` is the `AddCommGroup.DirectLimit` of `Pic (Lc Fq Ω ((j+1)!)) (Fc Fq F Ω ((j+1)!))` along the conorm maps; `Lc Fq Ω n` is the fixed field in $\Omega$ of $x \mapsto x^{q^n}$, `Fc Fq F Ω n = IntermediateField.adjoin F (Lc Fq Ω n)`, and `Pic K E` is the group of divisors (finitely supported $\mathbb Z$-valued functions on the places of $E/K$) modulo principal divisors. `PicBar0 Ω hk` is the kernel of the degree map `degBar Ω hk : PicBar Ω hk →+ ℤ` (the direct limit of the degree maps of the `Pic (Lc ..) (Fc ..)`, degrees taken over the constant field of each level). `fixedBar Ω hk m` is the subgroup `{x | (piBar Ω hk)^[m] x = x}`, where `piBar Ω hk` is the direct limit of the arithmetic Frobenius maps of the levels (induced by the automorphism of `Fc Fq F Ω n` over $F$ that is $c \mapsto c^q$ on `Lc Fq Ω n`). `Nat.card` is the cardinality and `Finite` says the subgroup is finite. The statement is not vacuous: the hypotheses hold e.g. for $F = \mathbb F_q(x)$ and $\Omega$ an algebraic closure of $F$, and the product is pinned down by the point counts $N_k$.
-- source:
--   F. K. Schmidt, Analytische Zahlentheorie in Körpern der Charakteristik p, Math. Z. 33 (1931), 1-32; M. Rosen, Number Theory in Function Fields, Springer GTM 210, Ch. 5 and 8 (constant field extensions, h = L(1)); H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., Springer GTM 254, Sec. 3.6 and Thm. 5.1.15; unit S4-PicDescent of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_c4.hex_12.Def_RPLib_F2_038
set_option autoImplicit false

open scoped Polynomial
open RamanujanPetersson.Places RamanujanPetersson.RR RamanujanPetersson.PicDescent

theorem RamanujanPetersson.PicDescent.natCard_frobeniusFixed_PicBar0_eq_prod_one_sub_pow
    (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
    (F : Type) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
    [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
    [Algebra.IsSeparable (RatFunc Fq) F]
    (Ω : Type) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω] [IsAlgClosed Ω]
    (hk : constField Fq F = ⊥) :
    ∃ ω : Multiset ℂ, Multiset.card ω ≤ 2 * genusF Fq F ∧
      (∀ w ∈ ω, ‖w‖ ≤ Real.sqrt (Fintype.card Fq)) ∧
      (∀ k : ℕ, 1 ≤ k →
        (numPoints Fq F k : ℂ) = 1 + (Fintype.card Fq : ℂ) ^ k - (ω.map (· ^ k)).sum) ∧
      ∀ m : ℕ, 1 ≤ m →
        Finite (fixedBar Ω hk m ⊓ PicBar0 Ω hk : AddSubgroup (PicBar Ω hk)) ∧
        (Nat.card (fixedBar Ω hk m ⊓ PicBar0 Ω hk : AddSubgroup (PicBar Ω hk)) : ℂ) =
          (ω.map fun w => 1 - w ^ m).prod := by
  sorry

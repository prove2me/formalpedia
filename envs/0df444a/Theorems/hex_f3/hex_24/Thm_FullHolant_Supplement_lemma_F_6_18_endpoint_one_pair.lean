-- Prove2me | Theorems.hex_f3.hex_24.Thm_FullHolant_Supplement_lemma_F_6_18_endpoint_one_pair
-- name    : FullHolant.Supplement.lemma_F_6_18_endpoint_one_pair
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:15:25.961652+00:00
-- url     : https://prove2.me/theorems/f3249aa1-83c4-5b99-a1f0-3b60dc477945
-- title:
--   Proposition F.6.18 (endpoint case) — with nonzero endpoints, at most one central complementary pair is nonzero
-- statement:
--   This is the nonzero-endpoint case in the proof of Proposition F.6.18 (Dihedral quaternary classification).
--
--   Let $N\ge3$ be odd and write $\mu_N$ for the $N$-th roots of unity. Let $\tilde q$ be an even-parity quaternary Walsh tensor with coordinates $p=\tilde q_{0000}\ne0$, $t=\tilde q_{1111}$ and $x_{ab}=\tilde q(\mathbf 1_{\{a,b\}})$ as in Equation (F.21). The central coefficients form the three complementary pairs
--   $$B_{01}=(x_{01},x_{23}),\qquad B_{02}=(x_{02},x_{13}),\qquad B_{03}=(x_{03},x_{12}).$$
--   Assume:
--
--   1. **Phase contractions (Equation (F.22)).** For some $\lambda\in\mu_N$, each pair $B_I=(x_I,x_{I^c})$ is either zero or of the form
--   $$B_I=(-p\lambda\alpha_I^{-1},\,-p\alpha_I),\qquad \alpha_I\in\mu_N .$$
--   2. **Reflection contractions.** The relations $R_N(x_{jk},x_{ik},x_{jl},x_{il})$ hold for the orderings $(i,j,k,l)=(2,1,0,3)$, $(3,1,0,2)$ and $(3,2,0,1)$, that is,
--   $$R_N(x_{01},x_{02},x_{13},x_{23}),\qquad R_N(x_{01},x_{03},x_{12},x_{23}),\qquad R_N(x_{02},x_{03},x_{12},x_{13}).$$
--   Here $R_N(a,b,c,d)$ means that, for some $\alpha\in\mu_N$, either $c=-\alpha a$ and $d=-\alpha b$, or $b=c=0$ and $d=\alpha a$, or $a=d=0$ and $c=\alpha b$.
--
--   Then at most one of the three central pairs is nonzero: no two of $x_{01},x_{02},x_{03}$ are simultaneously nonzero.
--
--   In the proof of Proposition F.6.18, this rules out two nonzero central coefficient pairs when the endpoints $p,t$ are nonzero. All four entries of the reflection-contraction matrix are then nonzero. Its only possible alternative in Lemma F.6.13 is the proportional one, which requires a ratio in $-\mu_N$, whereas Equation (F.22) puts all nonzero central coefficients in $-p\,\mu_N$. Hence, in the endpoint case, $\tilde q$ is supported on $\{0000,1111\}$ together with at most one central complementary pair.
--
--   **Formalization Note.** The six central coefficients are separate complex variables, and $\mu_N$-membership is written as $\alpha^N=1$. Only the three reflection relations that are needed are assumed.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Proposition F.6.18 ('If p,t != 0, Equation (F.22) puts all nonzero central coefficients in -p mu_N. For two nonzero central coefficient pairs, the 2-by-2 coefficient matrix of the reflection contraction has all four entries nonzero, and its only possible proportional alternative in Lemma F.6.13 requires a ratio in -mu_N, not mu_N. The cosets are disjoint for odd N.'), p.F-42 (PDF p.60); Equations (F.18)-(F.22) and the reflection-contraction matrix of Section F.6.5.2.

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_18_endpoint_one_pair (N : ℕ) (hN : Odd N) (p t lam : ℂ) (hp : p ≠ 0) (hlam : lam ^ N = 1)
    (x01 x02 x03 x12 x13 x23 : ℂ)
    (hB1 : (x01 = 0 ∧ x23 = 0) ∨
      ∃ α : ℂ, α ^ N = 1 ∧ x01 = -p * lam * α⁻¹ ∧ x23 = -p * α)
    (hB2 : (x02 = 0 ∧ x13 = 0) ∨
      ∃ α : ℂ, α ^ N = 1 ∧ x02 = -p * lam * α⁻¹ ∧ x13 = -p * α)
    (hB3 : (x03 = 0 ∧ x12 = 0) ∨
      ∃ α : ℂ, α ^ N = 1 ∧ x03 = -p * lam * α⁻¹ ∧ x12 = -p * α)
    (hR12 : ∃ α : ℂ, α ^ N = 1 ∧ ((x13 = -α * x01 ∧ x23 = -α * x02) ∨
      (x02 = 0 ∧ x13 = 0 ∧ x23 = α * x01) ∨ (x01 = 0 ∧ x23 = 0 ∧ x13 = α * x02)))
    (hR13 : ∃ α : ℂ, α ^ N = 1 ∧ ((x12 = -α * x01 ∧ x23 = -α * x03) ∨
      (x03 = 0 ∧ x12 = 0 ∧ x23 = α * x01) ∨ (x01 = 0 ∧ x23 = 0 ∧ x12 = α * x03)))
    (hR23 : ∃ α : ℂ, α ^ N = 1 ∧ ((x12 = -α * x02 ∧ x13 = -α * x03) ∨
      (x03 = 0 ∧ x12 = 0 ∧ x13 = α * x02) ∨ (x02 = 0 ∧ x13 = 0 ∧ x12 = α * x03))) :
    ¬ (x01 ≠ 0 ∧ x02 ≠ 0) ∧ ¬ (x01 ≠ 0 ∧ x03 ≠ 0) ∧ ¬ (x02 ≠ 0 ∧ x03 ≠ 0) := by sorry

end FullHolant.Supplement

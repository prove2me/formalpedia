-- Prove2me | Theorems.hex_f9.hex_5a.Thm_APSCounting893_Main_universal_resultant_coordinate_power
-- name    : APSCounting893.Main.universal_resultant_coordinate_power
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T22:51:48.80815+00:00
-- url     : https://prove2.me/theorems/f95ab37a-a083-5d8a-a963-f6b3b90fc5ca
-- title:
--   Coordinate-power specialization of the actual normalized resultant
-- statement:
--   Let $R$ be a commutative ring, let $n\ge1$, and let $F_0,\ldots,F_{n-1}$ be homogeneous forms in $X_0,\ldots,X_n$ of positive degrees $d_0,\ldots,d_{n-1}$. Let $b\ge1$ and put $\overline F_i=F_i(X_0,\ldots,X_{n-1},0)$. The actual normalized universal integer resultants, evaluated in $R$, satisfy
--   $$\operatorname{Res}_{d_0,\ldots,d_{n-1},b}(F_0,\ldots,F_{n-1},X_n^b)
--   =\operatorname{Res}_{d_0,\ldots,d_{n-1}}(\overline F_0,\ldots,\overline F_{n-1})^b.$$
--
--   This identifies the coordinate-monomial factor in the Poisson formula and provides the smaller-resultant term in the source's homotopy recursion. The identity is proved first as an identity of integer polynomials and then specialized, so no characteristic assumption or integral-domain hypothesis on $R$ is needed.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Theorem 4.3, printed pp. 23–24 (PDF pp. 25–26), and the smaller-resultant factors in Lemma 5.6, printed pp. 35–36 (PDF pp. 37–38), https://arxiv.org/pdf/2602.17904; Cox–Little–O’Shea, Using Algebraic Geometry, Chapter 3, Section 3, Exercise 8. The integer-polynomial argument generalizes the source field identity to arbitrary commutative coefficient rings. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.universal_resultant_coordinate_power
    {R : Type} [CommRing R] {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (hn : 0 < n) (hd : ∀ i,0 < d i) (hb : 0 < b)
    (F : Fin n → MvPolynomial (Fin (n+1)) R)
    (hF : ∀ i,(F i).IsHomogeneous (d i)) :
    homogeneousResultant (Fin.lastCases b d)
      (Fin.lastCases (MvPolynomial.X (Fin.last n)^b) F)=
    (homogeneousResultant d
      (fun i=>MvPolynomial.killCompl (Fin.castSucc_injective n) (F i)))^b := by sorry

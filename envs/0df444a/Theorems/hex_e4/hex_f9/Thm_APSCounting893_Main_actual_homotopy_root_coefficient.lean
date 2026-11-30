-- Prove2me | Theorems.hex_e4.hex_f9.Thm_APSCounting893_Main_actual_homotopy_root_coefficient
-- name    : APSCounting893.Main.actual_homotopy_root_coefficient
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T23:20:59.602579+00:00
-- url     : https://prove2.me/theorems/e4f9a8c3-bbd5-5476-9c66-265bbc102fe8
-- title:
--   Finite coefficient formula for an actual homotopy-root lift
-- statement:
--   Let $K$ be a field with a rational algebra structure, and let $G,F:K^n\to K^n$ be polynomial systems. Suppose $G(r)=0$ and $J=DG(r)$ has nonzero determinant. Let $\rho(t)\in K[[t]]^n$ be an actual solution of
--   $$H(t,\rho(t))=0,\qquad H(t,x)=(1-t)G(x)+tF(x),\qquad \rho(0)=r.$$
--   Write $Q(t,x)=J^{-1}H(t,x+r)$ and $\Delta(t,x)=\det D_xQ(t,x)$, retaining $t,x_1,\ldots,x_n$ as actual joint polynomial variables. For every coordinate $i$ and integer $N\ge0$,
--   $$[t^N]\rho_i(t)=\mathbf1_{N=0}r_i+
--   \sum_{\substack{b\in\mathbb N^n\\|b|\le2N}}(-1)^{|b|}
--   [t^Nx^b]\left(x_i\prod_j(Q_j(t,x)-x_j)^{b_j}\Delta(t,x)\right).$$
--
--   This connects the source's finite implicit coefficient expression to the actual homotopy-root lift. It includes order zero explicitly and uses the actual shifted system and its Jacobian determinant.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Definitions 5.5 and 5.8 and Lemmas 5.7, 5.9, 5.11, printed pp. 35–39 (PDF pp. 37–41), https://arxiv.org/pdf/2602.17904. In particular Lemma 5.11 reconstructs the actual roots from this finite coefficient expression. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Rat.Cast.Defs
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.actual_homotopy_root_coefficient {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}
    (G F : Fin n → MvPolynomial (Fin n) K) (r : Fin n → K)
    (hZero : ∀ j,MvPolynomial.eval r (G j)=0)
    (hDet : (Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))).det≠0)
    (rho : Fin n → PowerSeries K)
    (hConst : ∀ j,PowerSeries.constantCoeff (rho j)=r j)
    (hRoot : ∀ j,MvPolynomial.aeval rho
      ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G j)+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j))=0)
    (i : Fin n) (N : ℕ) :
    let J : Matrix (Fin n) (Fin n) K:=Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))
    let H : Fin n → MvPolynomial (Fin n) (Polynomial K):=fun j=>
      (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G j)+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j)
    let B : Matrix (Fin n) (Fin n) (Polynomial K):=Matrix.of (fun i j=>Polynomial.C (J⁻¹ i j))
    let Q:=shiftScalePolynomialSystem H (fun j=>Polynomial.C (r j)) B
    let P : Fin n → MvPolynomial (Fin (n+1)) K:=fun j=>MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
      (fun k : Fin n=>MvPolynomial.X k.succ) (Q j)
    PowerSeries.coeff N (rho i)=
      (if N=0 then r i else 0)+
      ∑ b : Fin n → Fin (2*N+1),
        if (∑ j : Fin n,(b j).val) ≤ 2*N then
          (-1 : K)^(∑ j : Fin n,(b j).val)*
            (MvPolynomial.X i.succ*
              (∏ j : Fin n,(P j-MvPolynomial.X j.succ)^((b j).val))*
              (Matrix.of (fun a j : Fin n=>MvPolynomial.pderiv j.succ (P a))).det).coeff
              (Finsupp.single 0 N+
                (Finsupp.onFinset Finset.univ (fun j=>(b j).val)
                  (by intro j hj;exact Finset.mem_univ j)).mapDomain Fin.succ)
        else 0 := by sorry

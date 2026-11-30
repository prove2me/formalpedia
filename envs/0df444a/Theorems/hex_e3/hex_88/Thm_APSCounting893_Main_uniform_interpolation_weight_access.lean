-- Prove2me | Theorems.hex_e3.hex_88.Thm_APSCounting893_Main_uniform_interpolation_weight_access
-- name    : APSCounting893.Main.uniform_interpolation_weight_access
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:35:33.529133+00:00
-- url     : https://prove2.me/theorems/e38828d6-9859-5c3c-8adc-d682f6e806df
-- title:
--   Uniform CH access to rational interpolation weights
-- statement:
--   For every finite consecutive grid $1,\ldots,M$ with $M\ge1$, let
--   $$\lambda_{M,a}(T)=\prod_{\substack{0\le j<M\\j\ne a}}\frac{T-(j+1)}{(a+1)-(j+1)},\qquad 0\le a<M.$$
--   There is one rational representation family $\rho$ whose output bit language belongs to counting level 14403, and constants $C,E$, such that
--   $$\rho\!\left(\operatorname{frame}(\operatorname{frame}(\operatorname{bits}(M-1))\Vert\operatorname{bits}(a))\Vert\operatorname{bits}(e)\right)
--   =[T^e]\lambda_{M,a}(T).$$
--   Every representation has a positive denominator and numerator and denominator bit lengths at most $2^{C(|w|+1)^E}$ on query word $w$. The count $M$ is supplied in binary and may be exponentially large in the input length. The value assertion also covers all words by decoding $M$ from the inner root frame and reducing the selected index modulo $M$. Coefficient indices beyond the degree return zero.
--
--   These are the inverse Vandermonde coefficients used in uniform interpolation, including the one-point grid and all coefficient queries.
-- source:
--   Derived implicit-oracle implementation of Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Lemmas 3.1–3.2, printed pp. 16–19 / PDF pp. 18–21, and Theorem 2.12(5), printed pp. 14–15 / PDF pp. 16–17, https://arxiv.org/pdf/2602.17904. Used by Corollary 5.13 and Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4. Linear-factor packing supplies the same interpolation weights without using the source’s Stirling expansion; the level 14403 is an implementation bound.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_interpolation_weight_access :
    ∃ (rho : Word → RationalPair) (C E : ℕ),
      AtCHLevel 14403 (RationalOutputBitLanguage rho) ∧
      (∀ x,0 < (rho x).2) ∧
      (∀ x,(rho x).1.natAbs.bits.length ≤ 2^polyBound C E x.length ∧
        (rho x).2.bits.length ≤ 2^polyBound C E x.length) ∧
      ∀ w,
        let x:=unframe w
        let M:=ofBits (unframe x)+1
        let a:=ofBits (dropFrame x)%M
        (rho w).value=(Lagrange.basis Finset.univ (fun i : Fin M=>(i.val : ℚ)+1)
          ⟨a,Nat.mod_lt _ (by omega)⟩).coeff (ofBits (dropFrame w)) := by sorry

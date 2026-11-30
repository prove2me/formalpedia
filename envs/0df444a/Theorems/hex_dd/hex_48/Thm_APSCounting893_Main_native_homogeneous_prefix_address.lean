-- Prove2me | Theorems.hex_dd.hex_48.Thm_APSCounting893_Main_native_homogeneous_prefix_address
-- name    : APSCounting893.Main.native_homogeneous_prefix_address
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T04:07:43.830664+00:00
-- url     : https://prove2.me/theorems/dd484127-ba57-4af6-a623-f16bb15ddcc7
-- title:
--   Polynomial-time packed coefficient addresses for homogeneous prefix systems
-- statement:
--   Suppose $N,s,d,r,t$ are ordinary polynomial-time natural-number functions on binary words. There is one ordinary polynomial-time function $A$ computing the packed original coefficient address for a prefix coefficient query. On inputs with $N+1\le|x|$, $s\le N$ and $r\le d$, let $B=d+2$ and
--   $$e_i=\left\lfloor t/B^i\right\rfloor\bmod B,\qquad w=\sum_{i<s}e_i.$$
--   Then
--   $$A<B^{N+1},\qquad \left\lfloor A/B^i\right\rfloor\bmod B=
--   \begin{cases}e_i,&i<s,\\r\mathbin{\dot-}w,&i=s,\\0,&i>s,\end{cases}$$
--   where dotted subtraction is subtraction truncated at zero.
--
--   These are precisely the exponent addresses for reading an affine prefix coefficient from the original homogeneous table. Even when $w>r$, the constructed address remains within the original box; homogeneity makes the addressed coefficient zero. All loop lengths and exponentiation lengths are capped on arbitrary inputs, and the stated input-length bound makes the caps inactive.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, beginning of Section 5, printed p. 31 (PDF p. 33), the restricted homogeneous forms F_(i,j) and affine forms f_(i,j), with packed exponent addressing as in Section 3.3, printed p. 20 (PDF p. 22). This is the binary address computation for the direct affine coefficient identity. https://arxiv.org/pdf/2602.17904. Used by STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.BigOperators.Fin
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.native_homogeneous_prefix_address (N s d r t : Word → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hs : ComputableTidilyInPolyTime s encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hr : ComputableTidilyInPolyTime r encBits encNat)
    (ht : ComputableTidilyInPolyTime t encBits encNat) :
    ∃ address : Word → ℕ,ComputableTidilyInPolyTime address encBits encNat ∧
      ∀ x,N x+1 ≤ x.length → s x ≤ N x → r x ≤ d x →
        address x < (d x+2)^(N x+1) ∧
        ∀ i : Fin (N x+1),
          address x/(d x+2)^i.val%(d x+2)=
            if i.val < s x then t x/(d x+2)^i.val%(d x+2) else
              if i.val=s x then r x-(∑ k : Fin (s x),t x/(d x+2)^k.val%(d x+2)) else 0 := by sorry

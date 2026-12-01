-- Prove2me | Theorems.hex_fe.hex_05.Thm_APSCounting893_Main_characteristic_free_generic_fiber_dimension
-- name    : APSCounting893.Main.characteristic_free_generic_fiber_dimension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T19:17:09.709915+00:00
-- url     : https://prove2.me/theorems/fe055dda-de38-5447-a844-0c52bbfa4b20
-- title:
--   The actual F(x)=F(z) generic-fiber dimension recovers image-closure dimension
-- statement:
--   Let k be any infinite field and let $F:k^n\to k^m$ be a polynomial map. Let $Y$ be the Zariski closure of its image, defined by the actual vanishing ideal. For an independent generic tuple z, form the actual quotient ring
--   $$
--   B_F=k(z)[x_1,\ldots,x_n]/(f_i(x)-f_i(z):1\le i\le m).
--   $$
--   Then
--   $$
--   \dim B_F+\dim Y=n.
--   $$
--   In particular this applies over the algebraic closure of every finite coefficient field, with no lower characteristic bound or separability assumption. It provides the geometric dimension identity used by the positive-characteristic image-dimension computation; no algorithmic complexity assertion is included in this lemma.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, first bullet: compute the dimension of F(x)=F(z) over k(z) and subtract it from n. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The proof uses actual generic-fiber localization and field-extension invariance, Stacks Project Tags 00P0 (Lemma 10.116.1), 00P3 (Lemma 10.116.5), and 030H (Lemma 9.26.5), https://stacks.math.columbia.edu/tag/00P0, https://stacks.math.columbia.edu/tag/00P3, https://stacks.math.columbia.edu/tag/030H.

import Definitions.hex_4c.hex_55.Def_APSCounting893_Main_GenericFiberCoordinate
import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.characteristic_free_generic_fiber_dimension {k : Type} [Field k] [Infinite k]
    {n m : ℕ} (F : PolynomialMap k n m) :
    ringKrullDim (GenericFiberCoordinateRing F)+RSCapacity.algDim (imageClosure F)=n := by sorry

-- Prove2me | Theorems.hex_f4.hex_8e.Thm_NCFactorClosure607_Circuits_Aux_subst_removal
-- name    : NCFactorClosure607.Circuits.Aux.subst_removal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:57:07.954974+00:00
-- url     : https://prove2.me/theorems/f48e0c60-8964-4ae5-9d03-8c70365ee4e1
-- title:
--   Matrix form of removal of a right cofactor
-- statement:
--   Matrix form of Theorem 3.1. Let $h\in F\langle X\rangle$ be nonzero of degree $b\ge1$ and let $(v,c,(d_\ell))$ be valid cofactor data for $h$: $|v| = b$, $c=[v]h\ne0$, and $d_\ell=[v_{\ell+1}\cdots v_b]h$ for $1\le\ell\le b$. With the transition matrices $M_x$ of (7), for every $g\in F\langle X\rangle$
--   $$c^{-1}\,\big[(gh)\big((M_x)_{x\in X}\big)\big]_{*,b} = g .$$
--
--   Combined with identity (8) this is exactly Theorem 3.1, $T(gh)=g$: the reset transitions cancel all contributions of the shorter words of $h$.
-- source:
--   V. Arvind, P. S. Joglekar, Factor Closure in Noncommutative Algebraic Complexity, STOC 2027 submission #607, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/607.pdf, Theorem 3.1 p.7-8 with Lemma 4.1 eq. (8)

import Mathlib
import Definitions.hex_4f.hex_a9.Def_NCFactorClosure607_Circuits_TransitionMatrices

namespace NCFactorClosure607.Circuits.Aux

theorem subst_removal {F : Type*} [Field F] {X : Type*} (h : FreeAlgebra F X)
    (data : CofactorData F X) (hb : 1 ≤ data.b) (hdata : data.ValidFor h)
    (g : FreeAlgebra F X) :
    algebraMap F (FreeAlgebra F X) data.c⁻¹ *
      data.substMatrix (g * h) none (some (Fin.last data.b)) = g := by sorry

end NCFactorClosure607.Circuits.Aux

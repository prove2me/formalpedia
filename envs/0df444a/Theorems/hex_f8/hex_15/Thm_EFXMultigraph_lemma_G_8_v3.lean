-- Prove2me | Theorems.hex_f8.hex_15.Thm_EFXMultigraph_lemma_G_8_v3
-- name    : EFXMultigraph.lemma_G_8_v3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:34:12.998709+00:00
-- url     : https://prove2.me/theorems/f815eaac-8dbf-5d0b-91be-51ab5940b1bc
-- title:
--   Update F2 preserves FP1, FP3w, FP4–FP7, FP8w and decreases the number of resented agents ($j\neq k$ in FP8)
-- statement:
--   Let $X$ be an allocation of a multigraph instance with cancelable valuations and $k,u,v$ three distinct agents such that $X$ satisfies FP1, FP3w, FP4–FP7 and FP8w with respect to $(k,u,v)$. Let $p\to q$ satisfy the preconditions of update rule F2 (Definition G.7): $A_q(X)\cup b_{p,q}\succ_q X_q$ and $q$ is a most-resented agent of $p$ with this property. Let $X'$ be the result of F2:
--   $$X'_q=A_q(X)\cup b_{p,q},\qquad X'_p=(X_p\setminus b_{p,q})\cup a_{p,q}.$$
--   Then $X'$ still satisfies FP1, FP3w, FP4–FP7 and FP8w with respect to $(k,u,v)$, and $|R(X')|<|R(X)|$.
--
--   Properties FP1–FP9 are those of Appendix G (p. 59) with respect to agents $(k,u,v)$: FP1 $X$ is height-one; FP3w for every $p\neq u$, if $k$ possesses $a_{k,p}$ then $a_{k,p}=b_{p,k}$ (as sets; label-robust form of FP3); FP4 $v$ weak most-resents $u$ and $a_{v,u}$ is a most valuable unit bundle for $v$; FP5 $X_u \succeq_u (A_u(X)\setminus(E_{u,v}\cup E_{u,k}))\cup b_{v,u}\cup a_{u,k}$; FP6 $X_r\succeq_r A_r(X)\cup b_{k,r}$ for all $k\to r$; FP7 for all $j\to i$ with $j\neq k$, $a_{j,k}\cup D_k(X)\preceq_k X_k$ or $k$ possesses $a_{k,j}$; FP9 $A_q(X)\cup b_{p,q}\preceq_q X_q$ for all $p\to q$.
--
--   **FP8 (restricted form, FP8w).** For every $k\to r$ and every agent $j\neq k$ that weak most-resents some agent and either equals $v$ or resents some agent,
--   $$a_{j,r}\cup D_r(X)\preceq_r X_r.$$
--   The paper's FP8 quantifies over every weak most-resenting $j$; the dumping phase of Lemma G.10 (rules (v) and the case $p=v$, $r=k$, p. 63–64) only uses FP8 for such $j$ (roots that resent somebody, and $v$). The restriction is needed because update F2 may turn a resented agent into a new non-resenting root that weak most-resents somebody, for which the paper's argument for FP8 does not apply.
--
--   This is Lemma G.8 with FP8 replaced by FP8w; it is the invariant of the F2 loop in Lemma G.9.
-- source:
--   arXiv:2606.18665v1, Appendix G, Definition G.7 and Lemma G.8 (p. 62); FP1–FP9 on p. 59; FP8 restricted as used in the proof of Lemma G.10 (pp. 63–64)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

theorem lemma_G_8_v3 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (k u v : Fin n) (hkuv : [k, u, v].Nodup)
    (hX : FP1 U X ∧ (∀ p, p ≠ u → Possesses I.graph X k p (U.a k p) → U.a k p = U.b p k) ∧
        FP4 U X u v ∧ FP5 U X k u v ∧ FP6 U X k ∧ FP7 U X k ∧
        (∀ r j i : Fin n, Resents U X k r → WeakMostResents U X j i → j ≠ k →
          (j = v ∨ ∃ w, Resents U X j w) → I.v r (U.a j r ∪ Dset U X r) ≤ I.v r (X r)))
    (p q : Fin n) (hF2 : F2Pre U X p q) :
    (FP1 U (updateF2 U X p q) ∧
        (∀ p', p' ≠ u → Possesses I.graph (updateF2 U X p q) k p' (U.a k p') → U.a k p' = U.b p' k) ∧
        FP4 U (updateF2 U X p q) u v ∧ FP5 U (updateF2 U X p q) k u v ∧
        FP6 U (updateF2 U X p q) k ∧ FP7 U (updateF2 U X p q) k ∧
        (∀ r j i : Fin n, Resents U (updateF2 U X p q) k r → WeakMostResents U (updateF2 U X p q) j i → j ≠ k →
          (j = v ∨ ∃ w, Resents U (updateF2 U X p q) j w) →
            I.v r (U.a j r ∪ Dset U (updateF2 U X p q) r) ≤ I.v r ((updateF2 U X p q) r))) ∧
      (resentedSet U (updateF2 U X p q)).card < (resentedSet U X).card := by sorry

end EFXMultigraph

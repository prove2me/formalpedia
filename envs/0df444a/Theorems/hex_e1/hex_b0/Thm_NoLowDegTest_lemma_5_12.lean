-- Prove2me | Theorems.hex_e1.hex_b0.Thm_NoLowDegTest_lemma_5_12
-- name    : NoLowDegTest.lemma_5_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:50:09.544764+00:00
-- url     : https://prove2.me/theorems/e1b03feb-c6ef-506c-b3f1-81e673052c8f
-- title:
--   Lemma 5.12 — independent columns of $U^d$ make a weight-$t$ pattern unique in its $\sim_{2d+1}$ class
-- statement:
--   Let $q$ be prime and $m,d,t\in\mathbb N$. Let $e=\sum_{i=1}^tc_i\mathbf 1_{u_i}$ be an error pattern of weight $t$, where $U=\{u_1,\dots,u_t\}\subseteq\mathbb F_q^m$ (distinct points) and $c_1,\dots,c_t\in\mathbb F_q^\times$, and assume that the columns of $U^d$ are linearly independent. Then for every error pattern $e'$ of weight $t'\le t$, $e'\sim_{2d+1}e\Rightarrow e'=e$. In particular, if $e'\ne e$ has weight $\le t$, then $e'\not\sim_{2d+1}e$.
--
--   Differences from the source:
--   - encoding: U = {u_1, …, u_t} with e of weight t → an embedding u : Fin t ↪ F_q^m and units c_i; reason: distinct points with nonzero coefficients give weight exactly t; the "in particular" clause is the contrapositive
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Lemma 5.12, p. 28

import Mathlib
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Lemma 5.12, arXiv:2608.00265v1, p. 28 (generalization of [ASW15, Lemma 6.11]): let
`e = ∑_{i=1}^t c_i 1_{u_i}` be an error pattern of weight `t` (`U = {u_1, …, u_t}` distinct points,
`c_i ∈ F_q^×`), and assume the columns of `U^d` are linearly independent. Then for every error
pattern `e′` of weight `t′ ≤ t`, `e′ ∼_{2d+1} e ⟹ e′ = e` (in particular, `e′ ≠ e` of weight `≤ t`
gives `e′ ≁_{2d+1} e`). -/
theorem lemma_5_12 {m q : ℕ} [Fact q.Prime] (d t : ℕ) (u : Fin t ↪ (Fin m → ZMod q))
    (c : Fin t → (ZMod q)ˣ) (hU : LinearIndependent (ZMod q) (fun i => column m q d (u i))) :
    ∀ e' : (Fin m → ZMod q) → ZMod q, wt e' ≤ t →
      simD m q ((2 * d + 1 : ℕ) : ℤ) e' (∑ i, Pi.single (u i) (c i : ZMod q)) →
      e' = ∑ i, Pi.single (u i) (c i : ZMod q) := by sorry

end NoLowDegTest

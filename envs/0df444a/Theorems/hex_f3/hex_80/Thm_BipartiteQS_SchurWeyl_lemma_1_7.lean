-- Prove2me | Theorems.hex_f3.hex_80.Thm_BipartiteQS_SchurWeyl_lemma_1_7
-- name    : BipartiteQS.SchurWeyl.lemma_1_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:02:10.747191+00:00
-- url     : https://prove2.me/theorems/f3802b59-980d-5f8d-a365-49fff049b637
-- title:
--   Lemma 1.7 — $\mathrm{Sym}^k(V)=\mathrm{Span}\{|v\rangle^{\otimes k}\}$ (normalisation read as $1/k!$)
-- statement:
--   Let $V=\mathbb C^d$ and let $\mathrm{Sym}^k(V)$ be the $k$-th symmetric power of $V$, the image of $V^{\otimes k}$ under the projection $\frac1{k!}\sum_{\pi\in S_k}\pi$. Then
--   $$\mathrm{Sym}^k(V)=\mathrm{Span}\{|v\rangle^{\otimes k}\mid |v\rangle\in V\}.$$
--
--   Differences from the source:
--   - reading: the projection (1/n!) ∑_π π → (1/k!) ∑_{π ∈ S_k} V(π); reason: typo: the sum runs over S_k, and 1/k! makes it a projection; the image does not depend on the nonzero scalar
--   - encoding: a vector space V (finite-dimensional by the standing assumption, p. x; the proof uses a basis e_1, …, e_d) → V = ℂ^d with V^{⊗k} as functions on words Fin k → Fin d; reason: choice of basis; same instances
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Lemma 1.7, p. 7

import Mathlib
import Definitions.hex_63.hex_78.Def_BipartiteQS_SchurWeyl_TensorActions

set_option autoImplicit false

namespace BipartiteQS.SchurWeyl

open Matrix

/-- **Lemma 1.7** (Christandl, arXiv:quant-ph/0604183v1, p. 7). Let `V = ℂ^d` and let `Sym^k(V)`
be the `k`-th symmetric power of `V`, the image of `V^{⊗k}` under the projection
`(1/k!) ∑_{π ∈ S_k} π`. Then `Sym^k(V) = Span{|v⟩^{⊗k} | |v⟩ ∈ V}`. -/
theorem lemma_1_7 (d k : ℕ) :
    LinearMap.range (Matrix.toLin'
        (((Nat.factorial k : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin k), permOp d k π)) =
      Submodule.span ℂ (Set.range fun v : Fin d → ℂ => tensorPowVec k v) := by sorry

end BipartiteQS.SchurWeyl

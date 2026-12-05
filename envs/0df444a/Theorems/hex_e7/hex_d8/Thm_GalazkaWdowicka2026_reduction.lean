-- Prove2me | Theorems.hex_e7.hex_d8.Thm_GalazkaWdowicka2026_reduction
-- name    : GalazkaWdowicka2026.reduction
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T01:53:19.200393+00:00
-- url     : https://prove2.me/theorems/e7d88312-8b1f-592f-a342-5f38ef48c82d
-- title:
--   Theorem 2.1: the minimum size and the bijection with minimisers of f_b
-- statement:
--   For every base $H$ and all integers $r_v\ge1$: $\mathrm{cer}(G(H,\mathbf r))=R+\min_{X\subseteq V(H)}f_{\mathbf b}(X)$; $\Phi(X)$ is a minimum certified dominating set for every minimiser $X$ of $f_{\mathbf b}$; every minimum certified dominating set equals $\Phi(X)$ for some minimiser $X$; and $\Phi$ is injective.
-- source:
--   M. Gałązka, H. Wdowicka, Minimum certified dominating sets in subdivided corona graphs, arXiv:2612.01611v1 (2026), Section 2, Theorem 2.1

import Definitions.hex_56.hex_17.Def_GalazkaWdowicka2026_Defs
import Mathlib

namespace GalazkaWdowicka2026

open Finset

theorem reduction {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (r : V → ℕ) (hr : ∀ v, 1 ≤ r v) :
    cerNum (corona H r) = R r + fmin H r ∧
    (∀ X, IsFMin H r X → IsMinCertDom (corona H r) (Phi H r X)) ∧
    (∀ D, IsMinCertDom (corona H r) D → ∃ X, IsFMin H r X ∧ Phi H r X = D) ∧
    (∀ X Y, Phi H r X = Phi H r Y → X = Y) := by sorry

end GalazkaWdowicka2026

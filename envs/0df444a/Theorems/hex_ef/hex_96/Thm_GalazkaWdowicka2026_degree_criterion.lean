-- Prove2me | Theorems.hex_ef.hex_96.Thm_GalazkaWdowicka2026_degree_criterion
-- name    : GalazkaWdowicka2026.degree_criterion
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T01:53:30.482397+00:00
-- url     : https://prove2.me/theorems/ef966d1b-2e8b-5c09-93bc-cb26dc4a85a6
-- title:
--   Theorem 4.1: when all inserted vertices form a minimum set
-- statement:
--   For every base $H$ and all integers $r_v\ge1$: $\Phi(\varnothing)$ is a minimum certified dominating set if and only if $d_H(v)\le b_v$ for every $v$. If these inequalities hold, the minimum certified dominating sets are exactly the sets $\Phi(X)$ with $X$ independent in $H$ and $d_H(v)=b_v$ for every $v\in X$; and $\Phi(\varnothing)$ is the unique minimum set if and only if every inequality is strict.
-- source:
--   M. Gałązka, H. Wdowicka, Minimum certified dominating sets in subdivided corona graphs, arXiv:2612.01611v1 (2026), Section 4, Theorem 4.1

import Definitions.hex_56.hex_17.Def_GalazkaWdowicka2026_Defs
import Mathlib

namespace GalazkaWdowicka2026

open Finset

theorem degree_criterion {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (r : V → ℕ) (hr : ∀ v, 1 ≤ r v) :
    (IsMinCertDom (corona H r) (Phi H r ∅) ↔ ∀ v, H.degree v ≤ r v + 1) ∧
    ((∀ v, H.degree v ≤ r v + 1) → ∀ D, IsMinCertDom (corona H r) D ↔
      ∃ X : Finset V, (∀ v ∈ X, H.degree v = r v + 1) ∧ H.IsIndepSet (X : Set V) ∧
        D = Phi H r X) ∧
    ((∀ v, H.degree v ≤ r v + 1) →
      ((∀ D, IsMinCertDom (corona H r) D → D = Phi H r ∅) ↔ ∀ v, H.degree v < r v + 1)) := by sorry

end GalazkaWdowicka2026

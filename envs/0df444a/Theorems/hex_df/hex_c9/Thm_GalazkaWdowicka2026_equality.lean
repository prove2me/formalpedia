-- Prove2me | Theorems.hex_df.hex_c9.Thm_GalazkaWdowicka2026_equality
-- name    : GalazkaWdowicka2026.equality
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T12:36:38.242057+00:00
-- url     : https://prove2.me/theorems/dfc9df0b-0da9-5a74-b6f2-95998ab6f8a3
-- title:
--   Corollary 2.3: gamma = cer exactly when the base edges form a matching
-- statement:
--   For every base $H$ and all integers $r_v\ge1$: $\gamma(G(H,\mathbf r))=\mathrm{cer}(G(H,\mathbf r))$ if and only if the edges of $H$ are pairwise disjoint; and in that case the minimum certified dominating sets are exactly the one set $\Phi(\varnothing)$ of all inserted vertices.
-- source:
--   M. Gałązka, H. Wdowicka, Minimum certified dominating sets in subdivided corona graphs, arXiv:2612.01611v1 (2026), Section 2, Corollary 2.3

import Definitions.hex_56.hex_17.Def_GalazkaWdowicka2026_Defs
import Mathlib

namespace GalazkaWdowicka2026

open Finset

theorem equality {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (r : V → ℕ) (hr : ∀ v, 1 ≤ r v) :
    (domNum (corona H r) = cerNum (corona H r) ↔
      ∀ e₁ ∈ H.edgeSet, ∀ e₂ ∈ H.edgeSet, e₁ ≠ e₂ → ∀ v, v ∈ e₁ → v ∉ e₂) ∧
    (domNum (corona H r) = cerNum (corona H r) →
      ∀ D, IsMinCertDom (corona H r) D ↔ D = Phi H r ∅) := by sorry

end GalazkaWdowicka2026

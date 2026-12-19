-- Prove2me | Theorems.hex_ea.hex_5d.Thm_DeliberationMatching_lemma_5_2
-- name    : DeliberationMatching.lemma_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:32:00.328436+00:00
-- url     : https://prove2.me/theorems/ea5def21-5bdf-50ca-81fb-8c374f355866
-- title:
--   Lemma 5.2 — $(X,Y,Z)$ is metric-realizable iff $Z\ge Z_{\min}$
-- statement:
--   Let $V$ be a finite electorate and $X,Y:V\to\mathbb R$. For every $Z:V\to\mathbb R$ the following are equivalent: (a) some pseudometric $d$ on $V\sqcup\{A,C,B\}$ realizes Eq. (8), i.e. $d(v,C)=Z(v)$, $d(v,A)=Z(v)-X(v)$, $d(v,B)=Z(v)+Y(v)$ for all $v$; (b) $Z(v)\ge Z_{\min}(v)$ for all $v$, with $Z_{\min}$ of Eq. (10) and $\|\cdot\|_\infty=\max_{v\in V}|\cdot|$.
--
--   Differences from the source:
--   - reading: realized by some metric d → realized by some pseudometric on V ⊕ {A, C, B}; reason: the paper's latent metric allows coinciding points; the sufficiency construction sets d(A,C) = ∥X∥∞, which is 0 when X ≡ 0
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Lemma 5.2, p. 13 (PDF 15)

import Mathlib
import Definitions.hex_4d.hex_16.Def_DeliberationMatching_ElectionInstance
import Definitions.hex_fe.hex_18.Def_DeliberationMatching_MassModel

set_option autoImplicit false

namespace DeliberationMatching

/-- **Lemma 5.2** (arXiv:2511.00986v2, p. 13): fix `X, Y : V → ℝ` on a finite electorate. A third
function `Z` is realized together with `X`, `Y` by some (pseudo)metric under Eq. (8) —
`d(v, C) = Z(v)`, `d(v, A) = Z(v) − X(v)`, `d(v, B) = Z(v) + Y(v)` — if and only if
`Z(v) ≥ Z_min(v)` for every voter, with `Z_min` of Eq. (10) and `∥·∥∞ = max_v |·|`. -/
theorem lemma_5_2 {V : Type} [Fintype V] (X Y Z : V → ℝ) :
    (∃ D : V ⊕ Cand3 → V ⊕ Cand3 → ℝ, IsPseudometric D ∧
        ∀ v, vcDist D v Cand3.C = Z v ∧ vcDist D v Cand3.A = Z v - X v ∧
          vcDist D v Cand3.B = Z v + Y v) ↔
      ∀ v, zminOn Finset.univ X Y v ≤ Z v := by sorry

end DeliberationMatching

-- Prove2me | Theorems.hex_f6.hex_29.Thm_WernerTwoCopy_lemma_6_6
-- name    : WernerTwoCopy.lemma_6_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:52.598758+00:00
-- url     : https://prove2.me/theorems/f6296499-cdfa-5585-b031-66b9626dbc76
-- title:
--   Lemma 6.6 — four-state marginal identity (36) and its Frobenius forms (37), (38)
-- statement:
--   For all $\psi,\chi,\phi,\zeta\in\mathbb C^{d_1}\otimes\mathbb C^{d_2}$,
--
--   $$
--   \mathrm{tr}\big[\mathrm{tr}_1(\psi\chi^*)\,\mathrm{tr}_1(\phi\zeta^*)\big]=\mathrm{tr}\big[\mathrm{tr}_2(\psi\zeta^*)\,\mathrm{tr}_2(\phi\chi^*)\big],
--   $$
--
--   a bilinear trace identity. Through the Frobenius inner product, for all $u,v,s,t\in\mathbb C^{d_1}\otimes\mathbb C^{d_2}$,
--
--   $$
--   \langle\mathrm{tr}_1(uv^*),\mathrm{tr}_1(st^*)\rangle_F=\langle\mathrm{tr}_2(tv^*),\mathrm{tr}_2(su^*)\rangle_F,\qquad
--   \langle\mathrm{tr}_2(uv^*),\mathrm{tr}_2(st^*)\rangle_F=\langle\mathrm{tr}_1(tv^*),\mathrm{tr}_1(su^*)\rangle_F .
--   $$
--
--   The identity of Eltschka and Siewert exchanges the vectors between the two marginals; its sum is the crossed polarization (Corollary 6.7).
--
--   Differences from the source:
--   - encoding: $d_1,d_2$ positive integers (Sections 5.1, 5.5) → $d_1,d_2\in\mathbb N$, $0$ included; reason: every vector and matrix space is zero, so the statement holds trivially there; the positive dimensions of Section 5.1 are a special case
-- source:
--   Fraser, Huber, Pozsgay, Vona, On the two-copy distillability of Werner states and a new partial trace inequality, arXiv:2607.24309v1, Lemma 6.6, Eqs. (36)–(38), p. 7

import Mathlib
import Definitions.hex_6f.hex_41.Def_WernerTwoCopy_PartialTrace
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner

open Matrix
open scoped ComplexOrder

namespace WernerTwoCopy

/-- **Lemma 6.6** (four-state marginal identity), arXiv:2607.24309v1, p. 7. For all
`ψ, χ, ϕ, ζ ∈ ℂ^{d1} ⊗ ℂ^{d2}`: `tr[tr₁(ψχ*) tr₁(ϕζ*)] = tr[tr₂(ψζ*) tr₂(ϕχ*)]` (36); and for all
`u, v, s, t`: `⟨tr₁(uv*), tr₁(st*)⟩_F = ⟨tr₂(tv*), tr₂(su*)⟩_F` (37) and
`⟨tr₂(uv*), tr₂(st*)⟩_F = ⟨tr₁(tv*), tr₁(su*)⟩_F` (38). -/
theorem lemma_6_6 (d1 d2 : ℕ) :
    (∀ ψ χ ϕ ζ : Fin d1 × Fin d2 → ℂ,
      (tr1 (outer ψ χ) * tr1 (outer ϕ ζ)).trace = (tr2 (outer ψ ζ) * tr2 (outer ϕ χ)).trace) ∧
    (∀ u v s t : Fin d1 × Fin d2 → ℂ,
      frobInner (tr1 (outer u v)) (tr1 (outer s t)) = frobInner (tr2 (outer t v)) (tr2 (outer s u))) ∧
    (∀ u v s t : Fin d1 × Fin d2 → ℂ,
      frobInner (tr2 (outer u v)) (tr2 (outer s t)) = frobInner (tr1 (outer t v)) (tr1 (outer s u))) := by sorry

end WernerTwoCopy

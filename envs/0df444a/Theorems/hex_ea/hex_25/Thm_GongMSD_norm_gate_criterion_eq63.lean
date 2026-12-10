-- Prove2me | Theorems.hex_ea.hex_25.Thm_GongMSD_norm_gate_criterion_eq63
-- name    : GongMSD.norm_gate_criterion_eq63
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:21:37.552032+00:00
-- url     : https://prove2.me/theorems/ea257fd2-b367-5eb1-9954-3620f55232cb
-- title:
--   Sec. 4.4, Eq. (63) — twisted $s$-orthogonality makes the transversal norm gate the norm gate on every logical qudit
-- statement:
--   Let $s\ge1$ and $G$ a matrix over $\mathbb F_{2^s}$ with $k$ logical rows satisfying Eq. (63): $\sum_i\prod_{j=1}^sg_{a_j,i}^{2^{j-1}}=1$ if $1\le a_1=\dots=a_s\le k$ and $0$ otherwise, for all $(a_1,\dots,a_s)$. Then the transversal norm gate $\bigotimes_i(|\gamma\rangle\mapsto(-1)^{\mathrm{Nm}(\gamma)}|\gamma\rangle)$ maps every code state $|\bar u\rangle$ to $(-1)^{\sum_{a\le k}\mathrm{Nm}(u_a)}|\bar u\rangle$: it acts as the norm gate on each logical qudit.
--
--   Differences from the source:
--   - reading: "One may check that this is ensured by the following condition" → Eq. (63) implies the exact logical norm-gate action on code states; reason: the text derives the phase polynomial (62) and asks it to equal $\sum_{a\le k}u_a^{2^s-1}$
--   - generalization: $G$ an X-generator matrix → any matrix $G$; reason: the identity on code states does not use full rank
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Norm-gate transversality criterion (Sec. 4.4, Eq. (63)), p. 31

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Norm-gate transversality criterion** (arXiv:2608.09727v1, Sec. 4.4, Eq. (63), p. 31). If `G`
over `F_{2^s}` satisfies twisted `s`-orthogonality, the transversal norm gate maps every code state
`|ū⟩` to `(-1)^{Σ_{a<k} Nm(u_a)}|ū⟩`: it acts as the norm gate on each logical qudit. -/
theorem norm_gate_criterion_eq63 (s : ℕ) (hs : 1 ≤ s) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (G : Fin m → ι → BinField s) (k : ℕ) (h63 : TwistedSOrth s G k)
    (u : Fin m → BinField s) :
    transversalDiag (fun _ γ => sgn (toBit (γ ^ (2 ^ s - 1)))) *ᵥ codeState G k u =
      sgn (∑ a : Fin m, if a.val < k then toBit (u a ^ (2 ^ s - 1)) else 0) • codeState G k u := by sorry

end GongMSD

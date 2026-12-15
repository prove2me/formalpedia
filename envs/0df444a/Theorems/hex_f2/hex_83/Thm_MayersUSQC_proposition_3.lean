-- Prove2me | Theorems.hex_f2.hex_83.Thm_MayersUSQC_proposition_3
-- name    : MayersUSQC.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:21:04.907908+00:00
-- url     : https://prove2.me/theorems/f2837cef-ef20-57c4-83f2-7657bffeba4f
-- title:
--   Proposition 3 — in the extended formalism $E_v=P_{c|q}E_{q|c}$
-- statement:
--   In the extended operator formalism on $H^C\otimes H^Q$, let $v=(c,q)$ be a view that respects C1 and C2. The POVM element of $v$, $E_v=\sum_{\hat v\mid v(\hat v)=v}P_{\hat c}\otimes E_{\hat q|\hat c}$, equals $P_{c|q}\otimes E_{q|c}$ with $P_{c|q}=\sum_{\hat c\mid c(\hat c,q)=c}P_{\hat c}$.
--
--   Differences from the source:
--   - encoding: H^C with orthogonal states |ĉ⟩, the operator P_ĉ E_{q̂|ĉ} on H^C ⊗ H^Q → H^C = ℂ^Ĉ, P_ĉ the matrix unit at (ĉ, ĉ), Kronecker product P_ĉ ⊗ E_{q̂|ĉ}; reason: the same operators
--   - reading: the general model of Section 3.4: a classical tape ĉ, quantum registers H^Q, outcomes q̂ (Section 3.3 works with a finite orthonormal basis) → finite types Ĉ, Q̂ and a finite-dimensional H^Q = ℂ^{dQ}; reason: the paper's preliminaries (p. 362) define the partial trace through a finite basis
-- source:
--   arXiv:quant-ph/9802025 (J. ACM 48(3) text), Proposition 3, p. 366

import Mathlib
import Definitions.hex_b4.hex_be.Def_MayersUSQC_GeneralModel

open scoped Kronecker

namespace MayersUSQC

/-- arXiv:quant-ph/9802025 (J. ACM 48(3) text), Proposition 3 (p. 366): let `v = (c, q)` be a view
on `v̂` that respects C1 and C2. The POVM element on `H^C ⊗ H^Q` associated with `v` is
`E_v = E_{(c,q)} = P_{c|q} E_{q|c}`, where `P_{c|q} = Σ_{ĉ | c(ĉ,q) = c} P_ĉ` (and `E_v` is the
sum of `E_v̂ = P_ĉ E_{q̂|ĉ}` over the outcomes `v̂ = (ĉ, q̂)` with view `v`, rule (7)). -/
theorem proposition_3 {Ch Qh Q C dQ : Type*} [Fintype Ch] [Fintype Qh] [Fintype dQ]
    [DecidableEq dQ] [DecidableEq Q] [DecidableEq C] [DecidableEq Ch]
    (M : GeneralModel Ch Qh Q C dQ) (E' : C → Q → Matrix dQ dQ ℂ) (hC2 : M.IsC2 E')
    (c : C) (q : Q) :
    M.povmExt c q = M.projCQ c q ⊗ₖ E' c q := by sorry

end MayersUSQC

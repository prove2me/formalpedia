-- Prove2me | Theorems.hex_e9.hex_c8.Thm_RegChannelRenyi_lemma_3_10
-- name    : RegChannelRenyi.lemma_3_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:55:55.797936+00:00
-- url     : https://prove2.me/theorems/e9c8df40-38b9-53e0-a84d-b04573c28ecc
-- title:
--   Lemma 3.10: for a confined input the test T can be replaced by S = λT + 1 at cost log 2
-- statement:
--   Let $E,F\in\mathrm{CPTP}(A,B)$, $s\in(0,1)$, $R$ a finite reference, $T>0$ on $R\otimes B$, $A=F^*_R(T)$, and let $\rho\in S(RA)$ be confined to width $L\ge0$ for $\log A$. Then there is $\lambda>0$ such that $S=\lambda T+1$ satisfies $\operatorname{tr}[\rho F^*_R(S)]\le e^L+1$ and $q_s(T,\rho)\le q_s(S,\rho)+\log2$ (78), where $q_s$ is that of (11) for the pair $(E,F)$.
--
--   Differences from the source:
--   - reading: q_s(T,ρ) with a first channel E that the lemma does not name → E ∈ CPTP(A,B) arbitrary (universally quantified); reason: q_s in (11) is defined for a pair E, F ∈ CPTP(A,B); the lemma holds for every such E
--   - encoding: tr[ρF*_R(S)] → real part of the trace; reason: the trace is real (ρ, F*_R(S) Hermitian, ρ ≥ 0)
--   - encoding: finite reference R → any finite index type r; reason: R is an arbitrary finite system
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Lemma 3.10, p. 9

import Mathlib
import Definitions.hex_2c.hex_8d.Def_RegChannelRenyi_Variational

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology

noncomputable section

namespace RegChannelRenyi

/-- Lemma 3.10 (arXiv:2609.29885v1, p. 9): for `F ∈ CPTP(A,B)`, `s ∈ (0,1)`, `T > 0`,
`A = F*_R(T)` and `ρ ∈ S(RA)` confined to width `L ≥ 0` for `log A`, there is `λ > 0` such that
`S = λT + 1` satisfies `tr[ρ F*_R(S)] ≤ e^L + 1` and `q_s(T,ρ) ≤ q_s(S,ρ) + log 2` (78); `q_s` is
that of (11) for the pair `(E, F)` with `E ∈ CPTP(A,B)` arbitrary. -/
theorem lemma_3_10 {a b r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype r] [DecidableEq r] (E F : MatrixMap a b ℂ) (hE : IsCPTP E) (hF : IsCPTP F)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (T : Matrix (r × b) (r × b) ℂ) (hT : T.PosDef)
    (ρ : Matrix (r × a) (r × a) ℂ) (hρ : IsDensity ρ) (L : ℝ)
    (hconf : IsConfined ρ (mlog (adjointMap (idTensor r F) T)) L) :
    ∃ l : ℝ, 0 < l ∧
      (ρ * adjointMap (idTensor r F) (l • T + 1)).trace.re ≤ Real.exp L + 1 ∧
      qfun E F s T ρ ≤ qfun E F s (l • T + 1) ρ + Real.log 2 := by sorry

end RegChannelRenyi

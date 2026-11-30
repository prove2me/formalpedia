-- Prove2me | Theorems.hex_e6.hex_09.Thm_TFIMPhaseDiagram_Classical_theorem_12_base
-- name    : TFIMPhaseDiagram.Classical.theorem_12_base
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-27T14:15:03.092322+00:00
-- url     : https://prove2.me/theorems/e609857c-fcc5-50f8-a2f9-7a8741ad04cd
-- title:
--   Theorem 12 (part 1): exact sampling of the product base law in $O(nM)$
-- statement:
--   Fix $n\ge1$ and $M\ge3$. Let $(K_i,w_i)_{i\le n}$ be well-defined cycle specifications (ordinary or parity cycles, with finite or pinning fields and a positive normalizer). Let $\eta\ge0$ be such that every $K_i$ is bounded by the coupling $K_M(\eta)$, with the infinite bound when $\eta=0$, and let $J$ be a symmetric $n\times n$ matrix. Put $\pi=\bigotimes_i\pi_i$, the product of the cycle laws, and
--   $$W(s)=\frac1{2M}\sum_{i,j}J_{ij}\langle s_i,s_j\rangle,\qquad \mu_\lambda=T_{\lambda W}\pi,\qquad L=n\lceil\|J\|_\infty\rceil+1 .$$
--   Write $\Delta(J)$ for the spectral width of $J$ and $\alpha_M(\eta)$ for the mesh-dependent semi-log-concavity constant.
--
--   There is one uniform admissible Real-RAM program and an absolute constant $a$ such that, on the encoded input $(n,M,J,(K_i,w_i))$, the program halts within $a\,n\,M$ steps on every random tape. Its spin output is measurable and is distributed exactly according to $\pi$.
--
--   This is the base-sampling clause of Theorem 12, part 1: each factor $\pi_i$ is sampled in $O(M)$ time.
-- source:
--   Thuy-Duong (June) Vuong, A computational phase diagram for the transverse field Ising model, STOC 2027 submission #739 (October 2026), canonical source.pdf SHA256 02138c3ee0da2e11c9830e41e823dc009b55592cecb60f77602c2a404f2ecfc7, printed p.8 = PDF p.8, Theorem 12, part 1; proof p.9 (Section A.2 'Proof of Theorem 12')

import Definitions.hex_5b.hex_51.Def_TFIMPhaseDiagram_Classical_sampling

set_option autoImplicit false
open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators
noncomputable section

namespace TFIMPhaseDiagram.Classical
/-- Theorem 12, p.8, part 1: sampling the product base law π in O(nM) time (uniform program). -/
theorem theorem_12_base :
  ∃ (Pbase : RAMProgram) (a : ℕ), Admissible Pbase ∧ 0 < a ∧
    ∀ (n M : ℕ), 0 < n → 3 ≤ M →
    ∀ (K : Fin n → CycleParameters M) (w : Fin n → Fin M → Field),
    (∀ i, ValidCycle (K i) (w i)) →
    ∀ (J : Matrix (Fin n) (Fin n) ℝ), J.IsSymm →
    ∀ η : ℝ, 0 ≤ η → (∀ i, BoundedCycle η (K i)) →
    SamplesSystem Pbase (a*n*M) n M (systemInput K w J) (systemBase K w) 0 := by sorry
end TFIMPhaseDiagram.Classical

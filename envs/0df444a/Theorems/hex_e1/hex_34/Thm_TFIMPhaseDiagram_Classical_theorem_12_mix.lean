-- Prove2me | Theorems.hex_e1.hex_34.Thm_TFIMPhaseDiagram_Classical_theorem_12_mix
-- name    : TFIMPhaseDiagram.Classical.theorem_12_mix
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-27T14:14:56.347904+00:00
-- url     : https://prove2.me/theorems/e1340726-911f-4ebe-8ab8-ae56e60434e4
-- title:
--   Theorem 12 (part 1): approximate sampling of $\mu_\lambda$ program
-- statement:
--   Fix $n\ge1$ and $M\ge3$. Let $(K_i,w_i)_{i\le n}$ be well-defined cycle specifications (ordinary or parity cycles, with finite or pinning fields and a positive normalizer). Let $\eta\ge0$ be such that every $K_i$ is bounded by the coupling $K_M(\eta)$, with the infinite bound when $\eta=0$, and let $J$ be a symmetric $n\times n$ matrix. Put $\pi=\bigotimes_i\pi_i$, the product of the cycle laws, and
--   $$W(s)=\frac1{2M}\sum_{i,j}J_{ij}\langle s_i,s_j\rangle,\qquad \mu_\lambda=T_{\lambda W}\pi,\qquad L=n\lceil\|J\|_\infty\rceil+1 .$$
--   Write $\Delta(J)$ for the spectral width of $J$ and $\alpha_M(\eta)$ for the mesh-dependent semi-log-concavity constant.
--
--   There is one uniform admissible Real-RAM program and an absolute constant $a$ with the following property. Let $0\le\lambda\le1$ with $\lambda\Delta(J)\alpha_M(\eta)<1$, put $C=(1-\lambda\Delta(J)\alpha_M(\eta))^{-1}$, and let $\epsilon\in(0,1)$. On input $(n,M,J,(K_i,w_i),\lambda,\epsilon)$ the program halts within
--   $$a\,n\,M\,\big(1+\lceil 2Cn\log(L/\epsilon)\rceil\big)$$
--   steps, and its output law is within total variation $\epsilon$ of $\mu_\lambda$.
--
--   This is the approximate-sampling clause of Theorem 12, part 1: time $O(Cn^2M\log(L/\epsilon))$.
-- source:
--   Thuy-Duong (June) Vuong, A computational phase diagram for the transverse field Ising model, STOC 2027 submission #739 (October 2026), canonical source.pdf SHA256 02138c3ee0da2e11c9830e41e823dc009b55592cecb60f77602c2a404f2ecfc7, printed p.8 = PDF p.8, Theorem 12, part 1; proof p.9 (Section A.2 'Proof of Theorem 12')

import Definitions.hex_5b.hex_51.Def_TFIMPhaseDiagram_Classical_sampling

set_option autoImplicit false
open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators
noncomputable section

namespace TFIMPhaseDiagram.Classical
/-- Theorem 12, p.8, part 1: approximate sampling of μ_λ within TV error ε in
O(C n² M log(L/ε)) time (uniform program). -/
theorem theorem_12_mix :
  ∃ (Pmix : RAMProgram) (a : ℕ), Admissible Pmix ∧ 0 < a ∧
    ∀ (n M : ℕ), 0 < n → 3 ≤ M →
    ∀ (K : Fin n → CycleParameters M) (w : Fin n → Fin M → Field),
    (∀ i, ValidCycle (K i) (w i)) →
    ∀ (J : Matrix (Fin n) (Fin n) ℝ), J.IsSymm →
    ∀ η : ℝ, 0 ≤ η → (∀ i, BoundedCycle η (K i)) →
    ∀ (lam : ℝ), 0 ≤ lam → lam ≤ 1 →
      lam*spectralWidth J*alphaMesh M η < 1 →
      let L := annealingLength J
      let μ := systemTilt K w J lam
      let C := 1/(1-lam*spectralWidth J*alphaMesh M η)
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        SamplesSystem Pmix (mixingBudget a n M C L ε) n M (systemInput K w J ++ [lam,ε]) μ ε := by sorry
end TFIMPhaseDiagram.Classical

-- Prove2me | Theorems.hex_f8.hex_81.Thm_FoundationsML_ModelSelection_joint_expectation_eq_conditional_form
-- name    : FoundationsML.ModelSelection.joint_expectation_eq_conditional_form
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:05:20.992658+00:00
-- url     : https://prove2.me/theorems/f881c9b0-276e-42d6-b6df-b4742e2be105
-- title:
--   $\mathbb E_D[g(x,y)]=\mathbb E_{D_X}[\eta g(x,+1)+(1-\eta)g(x,-1)]$
-- statement:
--   Expectations over labeled data reduce to expectations over $D_X$ weighted by $\eta$ (Section 4.7).
--
--   Let $D_X$ be a probability distribution on a measurable space $X$ and $\eta:X\to[0,1]$ measurable. Let $D$ be a distribution on $X\times\{-1,+1\}$ whose marginal on $X$ is $D_X$ and whose conditional label probability is $\eta(x)=\mathbb P[y=+1\mid x]$; that is, for every measurable $A\subseteq X$,
--   $$D(A\times\{+1\})=\int_A\eta\,dD_X,\qquad D(A\times\{-1\})=\int_A(1-\eta)\,dD_X.$$
--   Then for every bounded measurable $g:X\times\{-1,+1\}\to\mathbb R$,
--   $$\mathbb E_{(x,y)\sim D}\big[g(x,y)\big]=\mathbb E_{x\sim D_X}\big[\eta(x)\,g(x,+1)+(1-\eta(x))\,g(x,-1)\big].$$
--
--   This is the step used in Section 4.7 to express risks through $\eta$. With $g(x,y)=1_{f_h(x)\ne y}$ it gives
--   $$R(h)=\mathbb E_{x\sim D_X}\big[\eta(x)1_{h(x)<0}+(1-\eta(x))1_{h(x)\ge0}\big].$$
--   With $g(x,y)=\Phi(-yh(x))$ (for bounded $\Phi\circ h$) it gives Eq. (4.10),
--   $$\mathcal L_\Phi(h)=\mathbb E_{x\sim D_X}\big[\eta(x)\Phi(-h(x))+(1-\eta(x))\Phi(h(x))\big].$$
--
--   **Formalization Note.** Labels are encoded as `Bool`, with `true` standing for $+1$ and `false` for $-1$. The two defining identities of $D$ are stated with lower Lebesgue integrals of $\max(\eta,0)$ and $\max(1-\eta,0)$, which equal $\eta$ and $1-\eta$ here.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, p. 74 (derivation of R(h) in terms of eta) and p. 75 Eq. (4.10)

import Mathlib

open MeasureTheory Set

namespace FoundationsML.ModelSelection

/-- Conditioning on the label (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, Section 4.7, pp. 74-75, the derivations of `R(h)` and of Eq. (4.10)):
if a distribution `D` on `X × {−1,+1}` (labels encoded as `Bool`, `true = +1`) has `x`-marginal
`D_X` and conditional label probability `η(x) = P[y = +1 | x]`, then for every bounded measurable
`g`, `E_{(x,y)∼D}[g(x,y)] = E_{x∼D_X}[η(x) g(x,+1) + (1 − η(x)) g(x,−1)]`. -/
theorem joint_expectation_eq_conditional_form {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (D : Measure (X × Bool))
    (hD_pos : ∀ A, MeasurableSet A → D (A ×ˢ {true}) = ∫⁻ x in A, ENNReal.ofReal (η x) ∂DX)
    (hD_neg : ∀ A, MeasurableSet A →
      D (A ×ˢ {false}) = ∫⁻ x in A, ENNReal.ofReal (1 - η x) ∂DX)
    (g : X × Bool → ℝ) (hg : Measurable g) (M : ℝ) (hM : ∀ p, |g p| ≤ M) :
    ∫ p, g p ∂D = ∫ x, (η x * g (x, true) + (1 - η x) * g (x, false)) ∂DX := by sorry

end FoundationsML.ModelSelection

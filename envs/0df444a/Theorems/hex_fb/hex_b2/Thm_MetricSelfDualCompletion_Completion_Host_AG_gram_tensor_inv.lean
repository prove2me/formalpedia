-- Prove2me | Theorems.hex_fb.hex_b2.Thm_MetricSelfDualCompletion_Completion_Host_AG_gram_tensor_inv
-- name    : MetricSelfDualCompletion.Completion.Host.AG.gram_tensor_inv
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:57:08.372157+00:00
-- url     : https://prove2.me/theorems/fbb28b31-0d22-5871-a170-76d1b527f69e
-- title:
--   Inverse of the monomial trace Gram matrix $J^{\otimes h}$
-- statement:
--   Inverse of the trace Gram matrix of the standard monomial basis on the Garcia–Stichtenoth tower over $\mathbb F_{256}$, $q=16$.
--
--   Let $K$ be a field of characteristic $2$. Define $16\times16$ matrices indexed by $\{0,\dots,15\}$:
--   $$J_{ij}=[i+j=15]+[i+j=30],\qquad J'_{ij}=[i+j=15]+[i=j=0].$$
--   For $h\ge0$ and multi-indices $a,c\in\{0,\dots,15\}^h$,
--   $$\sum_{b\in\{0,\dots,15\}^h}\ \prod_{r=1}^{h}J_{a_rb_r}\ \prod_{r=1}^{h}J'_{b_rc_r}=[a=c].$$
--   That is, $(J^{\otimes h})^{-1}=J'^{\otimes h}$ over $K$.
--
--   By the fibre power-sum identity $\sum_{\beta\in\mathbb F_{16}}(y+\beta)^k=[k=15]+[k=30]$, the matrix $J^{\otimes h}$ is the Gram matrix of the trace form $(f,g)\mapsto\mathrm{Tr}(fg)$ on the monomials $m_a=\prod_r x_r^{a_r}$. Its explicit inverse expresses the coordinates of an element in the monomial basis through traces: if $f=\sum_a\gamma_am_a$, then $\gamma_a=\sum_c J'^{\otimes h}_{ac}\,\mathrm{Tr}(f\,m_c)$. This is the step that turns trace integrality into polynomial coordinates in the generation argument for the explicit AG codes.
-- source:
--   Garcia–Stichtenoth, J. Number Theory 61 (1996), second tower over F_{q^2}; trace form of the basis x_1^{a_1}...x_h^{a_h}; dual-basis computation as in Chao–Liu–Li–Ma–Wang, Quasilinear Encoding via Short Cartier Bases, §3

import Mathlib

namespace MetricSelfDualCompletion.Completion.Host.AG
theorem gram_tensor_inv {K : Type} [Field K] [CharP K 2] (h : ℕ) (a c : Fin h → Fin 16) :
    ∑ b : Fin h → Fin 16,
      (∏ r, (((if (a r : ℕ) + (b r : ℕ) = 15 then 1 else 0) +
          (if (a r : ℕ) + (b r : ℕ) = 30 then 1 else 0) : K))) *
      (∏ r, (((if (b r : ℕ) + (c r : ℕ) = 15 then 1 else 0) +
          (if (b r : ℕ) = 0 ∧ (c r : ℕ) = 0 then 1 else 0) : K))) =
      if a = c then 1 else 0 := by sorry
end MetricSelfDualCompletion.Completion.Host.AG

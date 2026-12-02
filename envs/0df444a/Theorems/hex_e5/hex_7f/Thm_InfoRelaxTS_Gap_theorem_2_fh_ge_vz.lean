-- Prove2me | Theorems.hex_e5.hex_7f.Thm_InfoRelaxTS_Gap_theorem_2_fh_ge_vz
-- name    : InfoRelaxTS.Gap.theorem_2_fh_ge_vz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:16:23.46875+00:00
-- url     : https://prove2.me/theorems/e57fc63b-f01d-52bb-a568-b5025553ad37
-- title:
--   Theorem 2 (part): $W^{\mathrm{IRS.FH}}(T,y)\ge W^{\mathrm{IRS.V\text{-}Zero}}(T,y)$
-- statement:
--   This is the inequality $W^{\mathrm{IRS.FH}}(T,y)\ge W^{\mathrm{IRS.V\text{-}Zero}}(T,y)$ of Theorem 2 (eqs. (152)–(153)) of Min, Maglaras and Moallemi, in the conjugate natural-exponential-family setting of Theorem 3.
--
--   Consider $K$ arms with natural-exponential-family rewards whose log-partition functions are $C^2$ with $A_b''\le L$, and a belief $y$ under which every arm's conjugate prior is proper. For $\omega\sim\mathcal I(y)$ let $\hat\mu_{a,i}$ be the posterior predictive mean of arm $a$ after its first $i$ rewards. Let $\mathcal N_T$ be the set of allocations $(n_1,\dots,n_K)$ of $T$ pulls. The performance bounds of IRS.FH and IRS.V-Zero are
--   $$
--   W^{\mathrm{IRS.FH}}(T,y)=\mathbb E\Big[T\max_a\hat\mu_{a,T-1}\Big],\qquad W^{\mathrm{IRS.V\text{-}Zero}}(T,y)=\mathbb E\Big[\max_{n\in\mathcal N_T}\sum_a\sum_{i<n_a}\hat\mu_{a,i}\Big].
--   $$
--   Then for every horizon $T$,
--   $$
--   W^{\mathrm{IRS.V\text{-}Zero}}(T,y)\le W^{\mathrm{IRS.FH}}(T,y).
--   $$
--
--   The V-Zero penalty values the $i$-th pull of an arm at the posterior mean available before that pull, whereas the FH penalty values every pull at the final posterior mean $\hat\mu_{a,T-1}$. The theorem says that the tighter V-Zero penalty yields a tighter performance bound, which is part of the monotonicity of the IRS hierarchy $W^{\mathrm{TS}}\ge W^{\mathrm{IRS.FH}}\ge W^{\mathrm{IRS.V\text{-}Zero}}$.
--
--   **Formalization Note** $W^{\mathrm{IRS.FH}}$ and $W^{\mathrm{IRS.V\text{-}Zero}}$ are `WFH` and `WVZ` of the shared setting file. Properness of every prior makes the outcome law a probability measure.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Theorem 2 (eq. (58)) and Appendix D.3.2, eqs. (151)-(162), pp. 58-59

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem theorem_2_fh_ge_vz {K : ℕ} [NeZero K] (M : NEFModel K) (L : ℝ)
    (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (T : ℕ) :
    WVZ M T y ≤ WFH M T y := by sorry

end InfoRelaxTS.Gap

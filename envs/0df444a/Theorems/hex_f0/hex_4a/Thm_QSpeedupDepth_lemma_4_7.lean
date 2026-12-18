-- Prove2me | Theorems.hex_f0.hex_4a.Thm_QSpeedupDepth_lemma_4_7
-- name    : QSpeedupDepth.lemma_4_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:47.405781+00:00
-- url     : https://prove2.me/theorems/f04a0106-ef73-5ba4-bf41-d7bdcfb5914e
-- title:
--   Lemma 4.7 (p. 12): regularity lemma, a decision tree of depth poly(t, 1/η, log(1/δ)) makes A_π η-regular w.p. 1 − δ
-- statement:
--   There is an absolute $C>0$ such that for every $t$-query algorithm $A$ on $N$ bits, $\eta>0$ and $\delta\in(0,1]$ there is a classical decision tree $T$ of depth $\le C(1+t+1/\eta+\ln(1/\delta))^C$ such that, for a uniform input $x$ and its root-to-leaf path $\pi$ (the restriction fixing the queried coordinates to their values in $x$), the restricted algorithm $A_\pi$ is $\eta$-regular with probability $\ge1-\delta$: $W_i(\pi)\le\eta$ for all $i$, where $W_i(\pi)=0$ if $\pi$ fixes $i$ and $W_i(\pi)=\mathbb E[W_i(x)\mid x\text{ consistent with }\pi]$ otherwise.
--
--   Differences from the source:
--   - reading: poly(t, 1/η, log(1/δ)) → explicit absolute constants, quantified before N, t, d and the algorithm; reason: convention R1: O, Ω, poly stand for absolute constants
--   - reading: A_π is η-regular → W_i(π) ≤ η for all i, with W_i(π) = 0 on coordinates fixed by π; reason: the paper's W_i(π) (§9.1, p. 36): A_π answers fixed coordinates itself
--   - encoding: δ > 0 → 0 < δ ≤ 1; reason: for δ ≥ 1 the conclusion is trivial (a probability ≤ 1, or a guarantee on a fraction 1 − δ ≤ 0) and log(1/δ) turns negative
--   - encoding: t-query quantum algorithm → ParallelQueryAlg N 1 t (1-parallel, t rounds); reason: a sequential t-query algorithm is a 1-parallel t-round algorithm (the paper's convention, §4 p. 7 and Claim A.1's proof p. 49)
--   - encoding: |0⟩, unitaries U_r, measurement operator M_0 (Definition 5.3) → ParallelQueryAlg: a starting unit vector init, linear isometry equivalences U, a linear contraction M0 on (ℂ^{[N]}⊗ℂ²)^{⊗t}⊗ℂ^{anc}; indices Fin N; rounds 1-based; reason: U_1|0⟩ ranges over all unit vectors, and a measurement operator is exactly a contraction, so the class of algorithms and their states, weights and acceptance probabilities are the same
-- source:
--   arXiv:2608.19158v1, Lemma 4.7, p. 12

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_4c.hex_f3.Def_QSpeedupDepth_Restrictions

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Lemma 4.7** (regularity lemma; arXiv:2608.19158v1, p. 12, restated p. 35). For a `t`-query
algorithm and `η > 0`, `δ ∈ (0, 1]` there is a decision tree of depth
`≤ C (1 + t + 1/η + ln(1/δ))^C` (`C` absolute) such that the restricted algorithm `A_π` is
`η`-regular with probability `≥ 1 − δ` over the root-to-leaf path `π` of a uniform input. -/
theorem lemma_4_7 : ∃ C : ℝ, 0 < C ∧ ∀ (N t : ℕ) (A : ParallelQueryAlg N 1 t) (η δ : ℝ),
    0 < η → 0 < δ → δ ≤ 1 →
      ∃ T : QMAvsQCMAH.DTree (Fin N) Unit, (T.depth : ℝ) ≤ C * (1 + t + 1 / η + Real.log (1 / δ)) ^ C ∧
        1 - δ ≤ prX (fun x => A.IsRegularAt (treePath T x) η) := by sorry

end QSpeedupDepth

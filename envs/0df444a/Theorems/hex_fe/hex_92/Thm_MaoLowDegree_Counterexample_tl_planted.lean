-- Prove2me | Theorems.hex_fe.hex_92.Thm_MaoLowDegree_Counterexample_tl_planted
-- name    : MaoLowDegree.Counterexample.tl_planted
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:18:28.483994+00:00
-- url     : https://prove2.me/theorems/fe92e7c4-36b2-412e-abab-b01a27ce1b99
-- title:
--   Rank deficit under the noisy tensor planted law
-- statement:
--   Fix $r\ge1$ and $M$. There is $B_0\ge1$ such that for every $B\ge B_0$ there is $\varepsilon_0\in(0,1)$ with the following property. For every rate $\varepsilon\le\varepsilon_0$ and every family of tensor data whose block size satisfies $m_n\le M(\lfloor\log_2 n\rfloor+1)$ eventually, the block tensor test declares "planted" on $T_\varepsilon P_n$ with probability tending to one, where $P_n$ is the planted law of the data.
--
--   As in Lemma 3.4, columns whose anchor edges survive the resampling are evaluations of degree-$rs$ polynomials in the latent point, so they span a space of dimension at most $\binom{rm}{\le rs}$, which is smaller than the number of such clean columns.
-- source:
--   Mao, The Polynomial-Time Low-Degree Conjecture is False, STOC 2027 submission #509, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/509.pdf, Lemma 3.4, pp.13-14

import Definitions.hex_14.hex_eb.Def_MaoLowDegree_TL_Spec
import Definitions.hex_6f.hex_04.Def_MaoLowDegree_TL_DSL

open Classical Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace MaoLowDegree.Counterexample

theorem tl_planted (r M : ℕ) (hr : 1 ≤ r) :
    ∃ B₀ : ℕ, 1 ≤ B₀ ∧ ∀ B ≥ B₀, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ ε : Rate, ε.val ≤ ε₀ → ∀ Dfam : (n : ℕ) → TData r n,
        (∀ᶠ n : ℕ in atTop, (Dfam n).m ≤ M * (Nat.log2 n + 1)) →
        Tendsto (fun n => prob (noise ε (vecLaw (Dfam n).vecs)) (fun Y => tlTest B Y = true))
          atTop (nhds 1) := by sorry

end MaoLowDegree.Counterexample

-- Prove2me | Theorems.hex_f0.hex_86.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_claims_i_ii
-- name    : PowerOfDUniversality.Diffusion.proposition_5_1_claims_i_ii
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T08:54:47.757165+00:00
-- url     : https://prove2.me/theorems/f0867a53-c499-56d8-895e-d9c44a5736cd
-- title:
--   Proof of Proposition 5.1, Claims (i)–(ii): JSQ$(n(N),d(N))$ and JSQ are close on the diffusion scale when $n(N)=o(\sqrt N)$
-- statement:
--   Let $\beta>0$, $b\ge2$, $k\ge2$ and let $\nu$ be a probability measure on $\mathbb R^k$. Assume that the ordinary JSQ policy has the diffusion limit (2.4) along every Halfin–Whitt sequence of systems with these parameters and arbitrary server counts $N_j\to\infty$ (Theorem 2.4 for $d(N)=N$, [8, Theorem 2]).
--
--   Let a Halfin–Whitt sequence of JSQ$(d(N))$ systems with $N=1,2,\dots$ servers be given, and let $n(N)$ satisfy $n(N)/\sqrt N\to0$. On the same primitives (S-coupling) run
--
--   1. the scheme JSQ$(n(N),d(N))$, which follows the JSQ$(d(N))$ choice when it is one of the $n(N)+1$ lowest ordered servers and otherwise uses the $(n(N)+1)$-th; and
--   2. the ordinary JSQ policy.
--
--   Then for every $t\ge0$ and $\varepsilon>0$,
--   $$\mathbb P\Bigl(\sup_{s\in[0,t]}\bigl\|\bar Q^{(n(N),d(N))}(s)-\bar Q^{\mathrm{JSQ}}(s)\bigr\|_1\ge\varepsilon\Bigr)\longrightarrow0 .$$
--
--   This combines Claims (i) and (ii) of the proof of Proposition 5.1. By Claim (i), MJSQ$(n(N))$ behaves like JSQ with $N-n(N)$ servers, and so has the JSQ diffusion limit. By Claim (ii), any scheme of the class CJSQ$(n(N))$ (such as JSQ$(n(N),d(N))$) is sandwiched between JSQ and MJSQ$(n(N))$ (Corollary 3.3), with negligible overflow when $b\ge2$, and so is asymptotically indistinguishable from JSQ on the diffusion scale.
--
--   **Formalization Note** The JSQ$(n,d)$ fallback is the deterministic position $n+1$; any fallback among the $n+1$ lowest servers keeps the scheme in CJSQ$(n)$, which is all the argument uses.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, p. 32, proof of Proposition 5.1, Claims (i) and (ii); Corollary 3.3 (p. 13)

import Mathlib
import Definitions.hex_3d.hex_50.Def_PowerOfDUniversality_Diffusion_Schemes
import Definitions.hex_bc.hex_d1.Def_PowerOfDUniversality_Diffusion_HalfinWhitt

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **Claims (i)–(ii) of the proof of Proposition 5.1** (Mukherjee, Borst, van Leeuwaarden &
Whiting, arXiv:1612.00723v2, p. 32): if `n(N)/√N → 0`, the scheme JSQ(n(N), d(N)) of the class
CJSQ(n(N)) and the ordinary JSQ policy, both S-coupled with a Halfin–Whitt sequence of JSQ(d(N))
systems, differ negligibly on the diffusion scale, provided JSQ has the diffusion limit (2.4)
along every Halfin–Whitt sequence of server counts (`JSQDiffusionLimitStatement`). -/
theorem proposition_5_1_claims_i_ii (β : ℝ) (hβ : 0 < β) (b : ℕ∞) (hb : 2 ≤ b) (k : ℕ)
    (hk : 2 ≤ k) (ν : Measure (Fin k → ℝ)) (hJSQ : JSQDiffusionLimitStatement β b k ν)
    (d : ℕ → ℕ) (lam : ℕ → ℝ) {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (Q₀ : ∀ N, Ω N → ℕ → ℕ) (E : ∀ N, Ω N → ℕ → ℝ)
    (M : ∀ N, Ω N → ℕ → Mark)
    (hseq : IsHWSequence β b k ν (fun N => N) d lam P Q₀ E M) (n : ℕ → ℕ)
    (hn : Tendsto (fun N : ℕ => (n N : ℝ) / Real.sqrt N) atTop (𝓝 0)) :
    CloseInProb P
      (fun N ω => diffusionProcessRule b N (jsqndPosition (n N)) (Q₀ N ω) (E N ω) (M N ω))
      (fun N ω => diffusionProcessRule b N jsqPosition (Q₀ N ω) (E N ω) (M N ω)) := by sorry

end PowerOfDUniversality.Diffusion

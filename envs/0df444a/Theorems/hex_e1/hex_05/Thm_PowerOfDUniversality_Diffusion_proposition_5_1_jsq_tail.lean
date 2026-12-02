-- Prove2me | Theorems.hex_e1.hex_05.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_jsq_tail
-- name    : PowerOfDUniversality.Diffusion.proposition_5_1_jsq_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:06:32.972506+00:00
-- url     : https://prove2.me/theorems/e105fb25-3ca5-59de-af3d-b1aa6b2ed608
-- title:
--   Proof of Proposition 5.1: JSQ mass above level $k$ is negligible on the diffusion scale
-- statement:
--   Let a Halfin–Whitt sequence of JSQ$(d(N))$ systems be given, with buffer $b\ge2$, parameter $\beta>0$, level $k\ge2$ and initial states with $Q_{k+1}(0)=0$, under which the ordinary JSQ policy has the diffusion limit (2.4). Run JSQ on the same primitives, with diffusion-scaled occupancy process $\bar Q^{\mathrm{JSQ}}$. Then for every $t\ge0$ and $\varepsilon>0$,
--   $$\mathbb P\Bigl(\sup_{s\in[0,t]}\sum_{i>k}\bar Q^{\mathrm{JSQ}}_i(s)\ge\varepsilon\Bigr)\longrightarrow0 .$$
--
--   The diffusion limit (2.4) has $\bar Q_i\equiv0$ for $i\ge k+1$, and the convergence holds in $\ell_1$ uniformly on compact time intervals. Hence the mass of JSQ above level $k$ is negligible on the diffusion scale. This controls the high levels in the $\ell_1$ comparison between CJSQ$(n(N))$ schemes and JSQ (Claim (ii) of the proof of Proposition 5.1).
--
--   **Formalization Note** The tail $\sum_{i>k}\bar Q_i(s)$ is written as the $\ell_1$ distance between the process and its truncation at level $k$, and the statement is `CloseInProb` of the two processes.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, p. 32, proof of Proposition 5.1, Claims (i)-(ii) (MJSQ(n(N)) as JSQ with N-n(N) servers; negligible overflow L^N(t) -> 0; Corollary 3.3), and Theorem 2.4 (pp. 7-8)

import Mathlib
import Definitions.hex_bc.hex_d1.Def_PowerOfDUniversality_Diffusion_HalfinWhitt
import Definitions.hex_2d.hex_89.Def_PowerOfDUniversality_Diffusion_Loss

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **JSQ has negligible mass above level `k`** (consequence of the diffusion limit (2.4), in
which `Q̄_i ≡ 0` for `i ≥ k + 1`; Mukherjee, Borst, van Leeuwaarden & Whiting, arXiv:1612.00723v2,
Theorem 2.4, pp. 7–8, as used on p. 32). For the JSQ policy run on the primitives of a Halfin–Whitt
sequence with `Q_{k+1}(0) = 0`, `P(sup_{s ≤ t} ∑_{i > k} Q̄_i(s) ≥ ε) → 0` for all `t ≥ 0`, `ε > 0`,
stated as closeness of the process and its truncation at level `k`. -/
theorem proposition_5_1_jsq_tail (β : ℝ) (hβ : 0 < β) (b : ℕ∞) (hb : 2 ≤ b) (k : ℕ)
    (hk : 2 ≤ k) (ν : Measure (Fin k → ℝ)) (hJSQ : JSQDiffusionLimitStatement β b k ν)
    (d : ℕ → ℕ) (lam : ℕ → ℝ) {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (Q₀ : ∀ N, Ω N → ℕ → ℕ) (E : ∀ N, Ω N → ℕ → ℝ)
    (M : ∀ N, Ω N → ℕ → Mark)
    (hseq : IsHWSequence β b k ν (fun N => N) d lam P Q₀ E M) :
    CloseInProb P
      (fun N ω => diffusionProcessRule b N jsqPosition (Q₀ N ω) (E N ω) (M N ω))
      (fun N ω s i => if i ≤ k then
        diffusionProcessRule b N jsqPosition (Q₀ N ω) (E N ω) (M N ω) s i else 0) := by
  sorry

end PowerOfDUniversality.Diffusion

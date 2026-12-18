-- Prove2me | Theorems.hex_ea.hex_1a.Thm_ExplainInfoDesign_corollary_4_1
-- name    : ExplainInfoDesign.corollary_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:26:42.822632+00:00
-- url     : https://prove2.me/theorems/ea1a81a8-fbb1-5829-b06d-728fdb208187
-- title:
--   Corollary 4.1 — OPT_I(K) has an (m+1)-pooling optimal K-signaling scheme
-- statement:
--   **Corollary 4.1.** The optimization problem $\mathrm{OPT}_{\mathcal I}(K)=\max_{(S,\pi):|S|\le K}U(\pi)$ has an $(m+1)$-pooling solution $\pi^*$: a $K$-signaling scheme with $U(\pi^*)=\mathrm{OPT}_{\mathcal I}(K)$ that is $(m+1)$-pooling. $F$ is a continuous prior on $[0,1]^m$, $m\ge1$, $u$ an upper semicontinuous interim utility, $K\ge1$.
--
--   Differences from the source:
--   - encoding: information policy (S, π) with |S| ≤ K → Scheme on the signal type Fin K; reason: any finite S with |S| ≤ K embeds into Fin K; unused signals are sent with probability 0
--   - reading: continuous prior F on [0,1]^m → IsContinuousPrior (cube m): a probability measure on [0,1]^m, absolutely continuous w.r.t. Lebesgue measure, with full support on [0,1]^m; reason: Section 2 defines the prior as absolutely continuous with full support on [0,1]; Section 4 carries it to [0,1]^m
--   - reading: (m+1)-pooling: divides [0,1]^m into finitely many convex subsets, at most m+1 signals per subset with posterior means inside it → finitely many convex parts covering [0,1]^m with F-null pairwise overlaps; each signal assigned to one part and sent F-a.s. only there; at most m+1 signals of positive probability per part, their posterior means in the part; reason: a division of the state space is up to F-null boundaries; zero-probability signals are never sent
--   - encoding: K a positive integer (Section 2) → 1 ≤ K; reason: for K = 0 there is no scheme
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Corollary 4.1, p. 17 (PDF 18)

import Mathlib
import Definitions.hex_26.hex_fc.Def_ExplainInfoDesign_OptSignaling
import Definitions.hex_4a.hex_6f.Def_ExplainInfoDesign_Pooling
open MeasureTheory Set

namespace ExplainInfoDesign

/-- **Corollary 4.1** (arXiv:2508.14196v4, p. 17). The optimization problem
`OPT_I(K) = max_{(S, π) : |S| ≤ K} U(π)` has an `(m + 1)`-pooling solution `π*`. Standing
assumptions of Section 4.1: continuous prior on `[0, 1]^m`, u.s.c. `u`; `K ≥ 1`. -/
theorem corollary_4_1 (m : ℕ) (hm : 1 ≤ m) (F : Measure (Fin m → ℝ))
    (hF : IsContinuousPrior (cube m) F) (u : (Fin m → ℝ) → ℝ) (hu : IsUtility (cube m) u)
    (K : ℕ) (hK : 1 ≤ K) :
    ∃ π : Scheme (Fin m → ℝ) K, expUtil F u π = OPT F u K ∧ IsPooling (m + 1) (cube m) F π := by sorry

end ExplainInfoDesign

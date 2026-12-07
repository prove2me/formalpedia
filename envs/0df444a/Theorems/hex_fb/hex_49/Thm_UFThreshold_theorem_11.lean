-- Prove2me | Theorems.hex_fb.hex_49.Thm_UFThreshold_theorem_11
-- name    : UFThreshold.theorem_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T10:10:28.810836+00:00
-- url     : https://prove2.me/theorems/fb493e11-acce-57c0-a7ed-eab58e734b3c
-- title:
--   Theorem 11 — a Cantor-like error configuration of size $\le((108/13)(d-3/4))^{\log_3 2}$ defeats the greedy decoder (corrected: detector indexing, final-readout detectors)
-- statement:
--   For every $d\ge3$ there is a set of single $X$ faults in the syndrome extraction circuit of Supplementary Information S1 for the $[[d^2,1,d]]$ surface code, at a number $N$ of locations with
--
--   $$
--   N\le 2^{\log_3[\frac{108}{13}(d-\frac34)]}=\Big[\frac{108}{13}\Big(d-\frac34\Big)\Big]^{\log_3 2}, \tag{72}
--   $$
--
--   on which the greedy decoder causes a logical error: a greedy run exists, and every greedy run (every tie-breaking rule and every choice of shortest paths) predicts the wrong logical $Z$ outcome.
--
--   Since $\log_3 2\approx0.6309<1$, the effective distance of the greedy decoder is $O(d^{0.6309})$, sublinear in $d$, in contrast with the UF decoder, which corrects every error of weight up to $\lfloor(d-1)/2\rfloor$.
--
--   Differences from the source:
--   - reading: 'there exists a set of error locations ... such that the greedy decoder causes a logical error' → a configuration of pure-X faults whose number of faulty locations is at most the bound, such that a greedy run exists and every greedy run mispredicts the logical flip; reason: the strict inequalities (74) make the pairing tie-free on this configuration, so the paper's argument applies to every tie-breaking rule
--   - reading: 'For the [[d^2,1,d]] surface code' → every d ≥ 3, S1 circuit; reason: the paper's circuit and every distance
--   - reading: N ≤ [(108/13)(d − 3/4)]^{log_3 2} ≈ 3.803 (d − 3/4)^{0.6309} → the exact bound ((108/13)(d − 3/4))^{log_3 2}; reason: the decimal form is a numerical gloss
--   - correction: detectors (S12): m̂_{f,i} := m_{f,0} if i = 0, m_{f,i−1} + m_{f,i} if i > 0, i ∈ [d] = {1,…,d}; no detector from the final readout → first-round detector m̂_{f,1} = m_{f,1}, and for every Z face a final-readout detector (parity of the face's final data outcomes) ⊕ m_{f,d}; reason: index typo (i ∈ [d] never equals 0); the memory experiment measures all data qubits at the end (p. 2), and without the final detectors a single data X error after round d flips the logical outcome undetected, so p_L ≥ Ω(p)
--   - encoding: data qubits (x, y) ∈ {1,…,d}^2, faces (S2) for odd d → data qubits {0,…,d−1}^2, faces by the rotated rule (corner (x,y) ∈ {−1,…,d−1}^2, X iff x+y odd), all d; reason: (S2) and (S5) use 0-based coordinates (digons D_y(0,2i), r_f = (−1/2, 2i+1/2)); for odd d the rule gives exactly (S2)-(S4), and the paper extends all arguments to even d (p. 15)
-- source:
--   Yoshida, Lake, Yamasaki, Proof of a finite threshold for the union-find decoder, arXiv:2602.20238v2, Theorem 11, p. 11

import Mathlib
import Definitions.hex_63.hex_b3.Def_UFThreshold_DetectorGraph

namespace UFThreshold

/-- Theorem 11 (arXiv:2602.20238v2, p. 11): for every `d ≥ 3` there is a configuration of pure-`X`
faults in the S1 circuit, at `N ≤ ((108/13)(d - 3/4))^{log_3 2}` locations, on which the greedy
decoder causes a logical error: a greedy run exists, and every greedy run (every tie-breaking
rule, every shortest-path choice) mispredicts the logical flip (72). -/
theorem theorem_11 (d : ℕ) (hd : 3 ≤ d) :
    ∃ c : Config d, (∀ ℓ q, (c ℓ q).2 = 0) ∧
      ((faultySet c).ncard : ℝ) ≤ ((108 / 13) * ((d : ℝ) - 3 / 4)) ^ Real.logb 3 2 ∧
      (∃ K, GreedyCorrection (detGraph d ErrType.X) (detBoundary d ErrType.X) (syndrome c) K) ∧
      ∀ K, GreedyCorrection (detGraph d ErrType.X) (detBoundary d ErrType.X) (syndrome c) K →
        predictedFlip K ≠ obsFlip c := by sorry

end UFThreshold

-- Prove2me | Theorems.hex_eb.hex_e1.Thm_UFThreshold_lemma_S1
-- name    : UFThreshold.lemma_S1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T10:10:41.797717+00:00
-- url     : https://prove2.me/theorems/ebe12f27-07ac-5dfc-8f53-5d8b46800ab0
-- title:
--   Lemma S1 — ball growth $|B_e(r)|\le 48\sqrt3\pi\,r^3$ in the detector graph (corrected: detector indexing, final-readout detectors)
-- statement:
--   For every $d\ge3$, the $X$-error and the $Z$-error detector graphs of the syndrome extraction circuit of Supplementary Information S1 satisfy the locality condition (5) with
--
--   $$
--   \Lambda=48\sqrt3\,\pi,\qquad\Delta=3, \tag{S13}
--   $$
--
--   that is, $|B_e(r)|\le 48\sqrt3\,\pi\,r^3$ for every edge $e$ and every integer $r\ge1$, where $B_e(r)$ is the set of edges within line-graph distance $r$ of $e$.
--
--   With this constant, Lemmas 6 and 7 apply to the detector graph and give the threshold $p_{\mathrm{th}}$ of (12).
--
--   **Formalization Note** The paper's proof bounds lattice points by the volume of a Euclidean ball (S15) and uses the edge length $\sqrt3$; neither step is valid as written (see Theorem 8). The statement keeps the paper's constant. A count of $|B_e(r)|$ in the circuit as formalized ($d\le7$, $r\le6$) gives $|B_e(r)|/r^3\le23<48\sqrt3\pi\approx261$.
--
--   Differences from the source:
--   - reading: 'the detector graph G corresponding to this syndrome extraction circuit' → the X- and Z-error detector graphs of the S1 circuit, for every d ≥ 3, with one boundary vertex per detector; reason: with a single shared boundary vertex all boundary edges would be at line-graph distance 1 and (5) fails
--   - reading: Eq. (5) for all e ∈ E and r ∈ Z_{>0} → LocalityBound: for integer r ≥ 1 the ball is finite and its cardinality is at most Λ r^Δ; reason: as in Lemma 6; finiteness is automatic in a finite graph
--   - correction: detectors (S12): m̂_{f,i} := m_{f,0} if i = 0, m_{f,i−1} + m_{f,i} if i > 0, i ∈ [d] = {1,…,d}; no detector from the final readout → first-round detector m̂_{f,1} = m_{f,1}, and for every Z face a final-readout detector (parity of the face's final data outcomes) ⊕ m_{f,d}; reason: index typo (i ∈ [d] never equals 0); the memory experiment measures all data qubits at the end (p. 2), and without the final detectors a single data X error after round d flips the logical outcome undetected, so p_L ≥ Ω(p)
--   - encoding: data qubits (x, y) ∈ {1,…,d}^2, faces (S2) for odd d → data qubits {0,…,d−1}^2, faces by the rotated rule (corner (x,y) ∈ {−1,…,d−1}^2, X iff x+y odd), all d; reason: (S2) and (S5) use 0-based coordinates (digons D_y(0,2i), r_f = (−1/2, 2i+1/2)); for odd d the rule gives exactly (S2)-(S4), and the paper extends all arguments to even d (p. 15)
-- source:
--   Yoshida, Lake, Yamasaki, Proof of a finite threshold for the union-find decoder, arXiv:2602.20238v2, Lemma S1, p. 16

import Mathlib
import Definitions.hex_7e.hex_4b.Def_UFThreshold_EdgeClustering
import Definitions.hex_63.hex_b3.Def_UFThreshold_DetectorGraph

namespace UFThreshold

/-- Lemma S1 (arXiv:2602.20238v2, p. 16): for every `d ≥ 3`, the `X`- and `Z`-error detector
graphs of the S1 syndrome extraction circuit satisfy the locality condition (5),
`|B_e(r)| ≤ Λ r^Δ` for every edge `e` and integer `r ≥ 1`, with `Λ = 48√3 π`, `Δ = 3` (S13). -/
theorem lemma_S1 (d : ℕ) (hd : 3 ≤ d) (τ : ErrType) :
    LocalityBound (detGraph d τ) (48 * Real.sqrt 3 * Real.pi) 3 := by sorry

end UFThreshold

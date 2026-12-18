-- Prove2me | Theorems.hex_ea.hex_90.Thm_QMAQCMASpecForr_lemma_6_1
-- name    : QMAQCMASpecForr.lemma_6_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:44:48.395949+00:00
-- url     : https://prove2.me/theorems/ea90245c-bf22-5445-84e7-e9843525f66c
-- title:
--   Lemma 6.1 (p. 29): Sampler^U(w, Δ) outputs a point of S ∖ Δ with probability ≥ 1/(36t²)
-- statement:
--   Under the Section 6 assumption on $\mathcal A$, let $(S,U)$ be a yes instance (at least $59/100$-spectrally Forrelated), $\Delta\subseteq S$ with $(\Delta,U)$ a no instance (at most $57/100$-spectrally Forrelated), and $w$ a witness accepted on $(S,U)$ with probability at least $2/3$. Then $\mathsf{Sampler}^U(w,\Delta)$, which makes $t$ queries to $U$ and none to $S$, outputs an element of $S\setminus\Delta$ with probability at least $\frac1{36t^2}$.
--
--   Differences from the source:
--   - reading: a t-query algorithm with q-bit classical witness solving spectral Forrelation → t queries to O_S and t to O_U (numS A = numU A = t) with completeness 2/3 on pairs SF >= 59/100 and soundness 1/3 on pairs SF <= 57/100 for all size-n pairs (SolvesSF); reason: the standing assumption of Section 6 (pp. 28-29)
--   - encoding: 'Sampler makes t queries to U and none to S' / 'CumulativeSampler makes 0 queries to S, vt queries to U' → structural: samplerDist and cumSamplerSuccess are defined from A, U, w and Delta only, and each Sampler run executes A only up to an S-query, i.e. at most its t U-queries; reason: the query counts are properties of the explicit algorithm
--   - encoding: 'the alphabetically first symbol not in Delta' → the string of least lexicographic index (bit 0 most significant); reason: Section 5.1 identifies {0,1}^n with [N] in lexicographic order
--   - encoding: quantum query algorithm over a fixed universal gate set on qubits (Definitions 5.1-5.2), output qubit measured → arbitrary unitaries V_0..V_T on C^{{0,1} x {0,1}^n x W} for a finite workspace W, interleaved with labelled phase-oracle gates; the output qubit is the query bit b; reason: p. 23 places no restriction on the interleaved unitaries; a finite workspace embeds into qubits; measuring a fixed qubit is the same up to a swap
--   - encoding: oracles S, U : {0,1}^n -> {0,1} → their sets of 1-inputs (Finset); reason: Remark 5.8
-- source:
--   arXiv:2511.09551v2, Lemma 6.1, p. 29

import Mathlib
import Definitions.hex_61.hex_ef.Def_QMAQCMASpecForr_QueryModel

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Lemma 6.1** (arXiv:2511.09551v2, p. 29). Under the Section 6 assumption on `A` (`q`-bit
classical witness, `t` queries to `𝒪_S` and `t` to `𝒪_U`, solves spectral Forrelation), let
`(S, U)` be a yes instance, `Δ ⊆ S` with `(Δ, U)` a no instance, and `w` a witness accepted on
`(S, U)` with probability at least `2/3`. Then `Sampler^U(w, Δ)` (which makes `t` queries to `U`
and none to `S`) outputs an element of `S ∖ Δ` with probability at least `1/(36t²)`. -/
theorem lemma_6_1 (n q t : ℕ) (Anc : Type) [Fintype Anc] [DecidableEq Anc] [Inhabited Anc]
    (A : QAlg n ((Fin q → Bool) × Anc)) (hS : numS A = t) (hU : numU A = t) (hA : SolvesSF A)
    (S U Δ : Finset (Cube n)) (hyes : (59 : ℝ) / 100 ≤ SF S U) (hΔ : Δ ⊆ S)
    (hno : SF Δ U ≤ (57 : ℝ) / 100) (w : Fin q → Bool) (hw : (2 : ℝ) / 3 ≤ accC A S U w) :
    1 / (36 * (t : ℝ) ^ 2) ≤ samplerSuccess A S U w Δ := by sorry

end QMAQCMASpecForr

-- Prove2me | Theorems.hex_de.hex_9f.Thm_QNonlinSingle_lemma_S2
-- name    : QNonlinSingle.lemma_S2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:14.680462+00:00
-- url     : https://prove2.me/theorems/de9f6f86-600a-50aa-8a95-c28c332f2758
-- title:
--   Lemma S2 — Var[M̂^U_k] = O(max{1/d, d^{k−1}/N_M^k}) under a unitary 2k-design
-- statement:
--   For every integer $k\ge2$ there is $C_k>0$ such that for every $d=2^n$, state $\rho$, $N_M$ and unitary $2k$-design, $\operatorname{Var}[\hat M^U_k]\le C_k\max\{1/d,\ d^{k-1}/N_M^k\}$.
--
--   Differences from the source:
--
--   - encoding: n-qubit Hilbert space H, d = 2^n, computational basis {|b⟩} → matrices indexed by Fin (2^n) for every n : ℕ; reason: the basis labels 0..d−1 are Fin (2^n); same instances
--   - encoding: ℰ forms a unitary 2k-design: Φ_ℰ = Φ_H for the 2k-fold twirl (S7) → IsHaarProb μH ∧ IsExactDesign μH ν (2k) (published: equal moment operators E[U^{⊗2k} ⊗ Ū^{⊗2k}]); for the protocol law also [IsProbabilityMeasure ν]; reason: the moment operator determines the twirl channel and conversely; the instance only lets Lean form the product law of the N_U draws and repeats the probability clause of IsExactDesign
--   - encoding: E and Var over U ∼ ℰ and the N_M Born-rule outcomes b_U → expect / var (Bochner integral of the bounded estimator) under cbneSetting ν ρ N_M, the joint law of (U, b_U); reason: the paper's E_U E_{b_U} is this joint expectation (Lemma S1 proof)
--   - reading: Var[M̂^U_k] = O(·) for a constant integer k independent of d → ∃ C > 0 depending only on the order, ∀ d = 2^n, ρ, N_M (and O): ≤ C · (·); reason: the O(·) constants in the proofs depend only on k; small d is absorbed into C
-- source:
--   arXiv:2605.09958v2, Lemma S2, SM p. 4 (PDF 14)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_e1.hex_a2.Def_QNonlinSingle_Experiment
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Lemma S2, SM p. 4 (PDF 14): under a unitary `2k`-design,
`Var[M̂^U_k] = O(max{1/d, d^{k−1}/N_M^k})`, the constant depending only on `k`. -/
theorem lemma_S2 (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n NM : ℕ) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (μH ν : Measure (U (2 ^ n))),
      IsDensity ρ → IsHaarProb μH → IsExactDesign μH ν (2 * k) →
      var (cbneSetting ν ρ NM) (fun x => Mhat k x.2) ≤
        C * max (1 / (2 ^ n : ℝ)) ((2 ^ n : ℝ) ^ (k - 1) / (NM : ℝ) ^ k) := by sorry

end QNonlinSingle

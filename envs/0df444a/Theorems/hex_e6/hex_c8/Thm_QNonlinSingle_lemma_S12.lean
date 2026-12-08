-- Prove2me | Theorems.hex_e6.hex_c8.Thm_QNonlinSingle_lemma_S12
-- name    : QNonlinSingle.lemma_S12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:43.161896+00:00
-- url     : https://prove2.me/theorems/e6c89a4a-bfd4-5953-bfa6-d69ec9942fa7
-- title:
--   Lemma S12 — variance of Γ̂^U_k(O) under a µ-approximate 2(k+1)-design (corrected: µ ≤ 1 as in Lemma S5)
-- statement:
--   For every integer $k>1$ there is $C_k>0$ such that for every $d=2^n$, state $\rho$, $N_M$, observable $O\succeq0$, $\mu\le1$ and $\mu$-approximate unitary $2(k+1)$-design, $\operatorname{Var}[\hat\Gamma^U_k(O)]\le C_k\operatorname{tr}(O)^2\max\{1/d,\ d^{k-1}/N_M^k\}+3\mu(\xi^O_k)^2$.
--
--   Differences from the source:
--
--   - encoding: n-qubit Hilbert space H, d = 2^n, computational basis {|b⟩} → matrices indexed by Fin (2^n) for every n : ℕ; reason: the basis labels 0..d−1 are Fin (2^n); same instances
--   - encoding: µ-approximate 2(k+1)-design (S8) → IsHaarProb μH ∧ IsApproxDesign μH ν (2(k+1)) µ; reason: Choi's theorem
--   - encoding: E and Var over U ∼ ℰ and the N_M Born-rule outcomes b_U → expect / var (Bochner integral of the bounded estimator) under cbneSetting ν ρ N_M, the joint law of (U, b_U); reason: the paper's E_U E_{b_U} is this joint expectation (Lemma S1 proof)
--   - reading: the first variance term = O(·) for a constant integer k independent of d → ∃ C > 0 depending only on the order, ∀ d = 2^n, ρ, N_M (and O): ≤ C · (·); reason: the O(·) constants in the proofs depend only on k; small d is absorbed into C
--   - correction: no restriction on µ (Lemma S12 as printed) → µ ≤ 1; reason: the proof is 'similar to Lemma S5' (SM p. 16), which assumes µ ≤ 1 and uses it in (S34) to bound (1+µ)Var + µ(3−µ)ξ² by O(·) + 3µξ²; Proposition S2 applies it with µ = c²δϵ²/(30t tr(O)²) < 1; excluded cases: µ > 1, where (1+µ)Var_exact is not O(tr(O)² max{·}) uniformly in µ
-- source:
--   arXiv:2605.09958v2, Lemma S12, SM p. 16 (PDF 26)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_c0.hex_20.Def_QNonlinSingle_Design
import Definitions.hex_e1.hex_a2.Def_QNonlinSingle_Experiment
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Lemma S12, SM p. 16 (PDF 26), with the premise `μ ≤ 1` of Lemma S5
(corrected): for `k > 1`, `O ≥ 0` and a `μ`-approximate unitary `2(k+1)`-design,
`Var[Γ̂^U_k(O)] = O(tr(O)² · max{1/d, d^{k−1}/N_M^k}) + 3μ(ξ^O_k)²`. -/
theorem lemma_S12 (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n NM : ℕ) (ρ O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (μH ν : Measure (U (2 ^ n))) (mu : ℝ),
      IsDensity ρ → O.PosSemidef → IsHaarProb μH → mu ≤ 1 →
      IsApproxDesign μH ν (2 * (k + 1)) mu →
      var (cbneSetting ν ρ NM) (fun x => Gammahat O k x.1 x.2) ≤
        C * O.trace.re ^ 2 * max (1 / (2 ^ n : ℝ)) ((2 ^ n : ℝ) ^ (k - 1) / (NM : ℝ) ^ k) +
          3 * mu * xi ρ O k ^ 2 := by sorry

end QNonlinSingle

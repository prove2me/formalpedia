-- Prove2me | Theorems.hex_f1.hex_ff.Thm_UncloneableBit_lemma_2
-- name    : UncloneableBit.lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:58:49.576843+00:00
-- url     : https://prove2.me/theorems/f1fff714-e4bd-5004-a2e6-0e7b473d002e
-- title:
--   Lemma 2: an $\varepsilon$-optimal symmetric cloning attack on $Q_{\mathcal U(d),2}$ with continuous measurements
-- statement:
--   For every even $d=2k\ge2$ and every $\varepsilon>0$ there is a symmetric cloning attack $A=(H,\{B^U_x\},\Phi)$ for $Q_{\mathcal U(d),2}$ — Bob and Charlie both hold $H=\mathbb C^b$ for some $b\in\mathbb N$ and both measure $\{B^U_x\}_x$ — such that $U\mapsto B^U_x$ is continuous for each $x$ and $\mathfrak c(Q_{\mathcal U(d),2},A)\ge\mathfrak c(Q_{\mathcal U(d),2})-\varepsilon$.
--
--   Differences from the source:
--   - encoding: d ∈ ℕ even, H_A = ℂ² ⊗ ℂ^{d/2} (register {0,1} × [d/2]) → d = 2k with k ≥ 1, H_A indexed by Fin 2 × Fin k; reason: Definition 1's register; d = 0 is excluded because σ_x = (2/d)|x⟩⟨x| ⊗ I is undefined there
--   - encoding: finite-dimensional registers H_B, H_C (p. 22) → Fin b, Fin c for b, c ∈ ℕ; reason: every finite-dimensional Hilbert space is ℂ^b for some b; all dimensions are quantified
--   - encoding: c(Q) = sup_A c(Q, A) → sSup of the success probabilities of all attacks on Fin b, Fin c, b, c ∈ ℕ; reason: the set is nonempty and contained in [0, 1] (the trace terms are probabilities), so sSup is the true supremum
--   - encoding: POVMs {B^k_x}, {C^k_x} for each key k, and c(Q) the supremum over all cloning attacks → POVM families with entrywise measurable key dependence (fields of CloningAttack), and c(Q) the supremum over such attacks; reason: Eq. (2) integrates k ↦ Tr[(B^k_x ⊗ C^k_x)Φ(σ^k_x)], which needs measurability, and the proof of Lemma 2 (p. 6) takes the near-optimal attack with measurable key dependence
-- source:
--   Bhattacharyya, Broadbent and Culf, arXiv:2603.08916v2, Lemma 2, p. 6

import Mathlib
import Definitions.hex_3c.hex_b6.Def_UncloneableBit_Cloning

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MeasureTheory

namespace UncloneableBit

/-- Lemma 2, arXiv:2603.08916v2, p. 6: for all `ε > 0` there is a symmetric cloning attack
`A = (H, {B^U_x}, Φ)` for `Q_{U(d),2}` (`d = 2k`; Bob and Charlie both hold `H = ℂ^b` and measure
`B^U_x`) such that `U ↦ B^U_x` is continuous and `c(Q_{U(d),2}, A) ≥ c(Q_{U(d),2}) − ε`. -/
theorem lemma_2 (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ (b : ℕ) (att : CloningAttack (haarQECM k) (Fin b) (Fin b)),
      att.IsSymmetric ∧ (∀ x, Continuous fun U => att.Bm U x) ∧
        cloningValue (haarQECM k) - ε ≤ successProb att := by sorry

end UncloneableBit

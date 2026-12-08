-- Prove2me | Theorems.hex_f8.hex_bb.Thm_PrivCapNonAdd_lemma_4
-- name    : PrivCapNonAdd.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:12.15767+00:00
-- url     : https://prove2.me/theorems/f8bb05ba-b942-54d9-a2cc-2441e7c95a96
-- title:
--   Lemma 4, Eq. (14) — $I(J_1;A_2B_3|B_0)\le\frac1kI(J_1^k;A_2B_3|B_0)+\frac1k\sum_{\ell<k}I(J_\ell;J_{\ell+1}^k|B_0)$
-- statement:
--   Let $k\ge1$ and let $A_1=A_{11}\otimes\dots\otimes A_{1k}$ be the control register of $\mathcal T^k_{\mathcal N}$, each $A_{1\ell}$ of dimension $|E|^2$ with its computational basis. Let $A_2$ and $B_3$ be arbitrary finite-dimensional systems. For every state $\sigma^{A_1A_2B_3}$ let
--   $$\omega^{B_0J_1^kA_2B_3}=\int_UdU\,[U]^{B_0}\otimes\sum_{j_1\dots j_k}\bigotimes_{\ell=1}^k[j_\ell]^{J_\ell}\otimes\langle j_1\dots j_k|U^{A_1}\sigma U^{A_1\dagger}|j_1\dots j_k\rangle,$$
--   with $U$ Haar distributed on $U(A_1)$. Then
--   $$I(J_1;A_2B_3\mid B_0)\ \le\ \frac1kI(J_1^k;A_2B_3\mid B_0)+\frac1k\sum_{\ell=1}^{k-1}I(J_\ell;J_{\ell+1}^k\mid B_0)\qquad(14),$$
--   where $I(X;Y)=H(X)+H(Y)-H(XY)$ and the quantities conditional on $B_0$ are averages over $U$.
--
--   Differences from the source:
--   - encoding: A1 = A11 ⊗ … ⊗ A1k, each A1ℓ of dimension |E|^2 with a fixed computational basis {|j⟩}, j = 1, …, |E|^2 → CtrlReg k e = Fin k → e × e, the computational basis indexed by e × e, registers indexed 0, …, k−1; reason: relabelling of a basis of the same dimension c = |E|^{2k}; the Weyl operator W_j is indexed by the same j ∈ E × E
--   - reading: any integer k → k : ℕ+ (k ≥ 1); reason: δ(k) = (5 + 4 log|E|)/k and the k registers A11, …, A1k need k ≥ 1
-- source:
--   K. Li, A. Winter, X. Zou, G.-C. Guo, The private capacity of quantum channels is not additive, arXiv:0903.4308v2, Lemma 4, p. 6

import Mathlib
import Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic
import Definitions.hex_ff.hex_8d.Def_PrivCapNonAdd_LChannel
import Definitions.hex_04.hex_23.Def_PrivCapNonAdd_Gadget

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

namespace PrivCapNonAdd

/-- arXiv:0903.4308v2, Lemma 4 (p. 6), Eq. (14): for `k ≥ 1`, the control register
`A1 = A11 ⊗ … ⊗ A1k` (each `A1ℓ ≅ ℂ^{E×E}`) and any state `σ^{A1A2B3}`, let
`ω = ∫ dU [U]^{B0} ⊗ Σ_{j⃗} ⊗_ℓ [j_ℓ]^{J_ℓ} ⊗ ⟨j⃗|U σ U†|j⃗⟩`. Then
`I(J1; A2B3|B0) ≤ (1/k) I(J_1^k; A2B3|B0) + (1/k) Σ_{ℓ=1}^{k−1} I(J_ℓ; J_{ℓ+1}^k|B0)`,
the `B0`-conditional informations being Haar averages over `U` (registers indexed from `0`). -/
theorem lemma_4 {e a2 b3 : Type} [Fintype e] [DecidableEq e] [Fintype a2] [DecidableEq a2]
    [Fintype b3] [DecidableEq b3] (k : ℕ+)
    (σ : Matrix (CtrlReg k e × (a2 × b3)) (CtrlReg k e × (a2 × b3)) ℂ) (hσ : IsDensity σ) :
    ∫ U, cqMutJQ {(⟨0, k.pos⟩ : Fin k)} (measBlock U σ) ∂haarU (CtrlReg k e) ≤
      (1 / (k : ℝ)) * ∫ U, cqMutJQ Finset.univ (measBlock U σ) ∂haarU (CtrlReg k e) +
      (1 / (k : ℝ)) * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin k => ℓ.val + 1 < (k : ℕ)),
        ∫ U, cqMutJJ {ℓ} (Finset.univ.filter (fun i : Fin k => ℓ < i)) (measBlock U σ)
          ∂haarU (CtrlReg k e) := by sorry

end PrivCapNonAdd

-- Prove2me | Theorems.hex_dc.hex_da.Thm_QCatCVQC_claim_8
-- name    : QCatCVQC.claim_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:57.076847+00:00
-- url     : https://prove2.me/theorems/dcdaf7fa-4ba3-5866-801e-c9a2cacd299d
-- title:
--   Claim 8 — law of the ValEst estimate
-- statement:
--   Let $\{|\psi_j\rangle\}$ be an orthonormal eigenbasis of the acceptance operator with eigenvalues $e_j$, $q_j=e_j/2+1/4$ and $t=\lceil64\epsilon^{-2}\ln(16/\delta)\rceil$. If $|\psi\rangle=\sum_j\alpha_j|\psi_j\rangle$, the estimate is distributed as: sample $j$ with probability $|\alpha_j|^2$, then $X\sim\mathrm{Bin}(2t,q_j)$, $P=X/t-\tfrac12$, with $\mathbb E[P\mid j]=e_j$; every run is included, nothing is clipped or postselected. Moreover
--
--   $$\Pr[|P-e_j|\ge\epsilon/3\mid j]\le2e^{-t\epsilon^2/9}\le\delta/8,\qquad\Pr[\text{reset failure}\mid j]\le(5/8)^t\le\delta/8.$$
--
--   Differences from the source:
--   - encoding: ValEst of [CMSZ22] → the procedure recalled in the proof of Lemma 15 (QCatCVQC.Repair_Defs), discarding R and T; reason: the paper's own description; its 'R'' is a typo
--   - reading: conditional on j → for the input |ψ_j⟩ itself (reset failure) and for the binomial law with parameter q_j (tail); reason: the blocks are orthogonal and preserved
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 81 (PDF 84), Claim 8

import Mathlib
import Definitions.hex_e8.hex_02.Def_QCatCVQC_Repair_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Claim 8 ([CMSZ22], Lemma 4.5 + Proposition 4.7 + Chernoff Bound)** (proof of Lemma 15;
arXiv:2602.09282v2, p. 81, PDF 84). Let `{|ψ_j⟩}` be an orthonormal eigenbasis of the acceptance
operator `V` with eigenvalues `e_j`, `q_j = e_j/2 + 1/4`, `t = ⌈64 ε^{−2} ln(16/δ)⌉`. If
`|ψ⟩ = Σ_j α_j |ψ_j⟩`, the estimator distribution of `ValEst` is obtained by sampling `j` with probability
`|α_j|²` and then `X ∼ Bin(2t, q_j)`, `P = X/t − 1/2`, with `E[P | j] = e_j`; every run is included
(reset failures too), the estimate is neither clipped nor postselected. Moreover
`Pr[|P − e_j| ≥ ε/3 | j] ≤ 2e^{−tε²/9} ≤ δ/8` and `Pr[reset failure | j] ≤ (5/8)^t ≤ δ/8`. -/
theorem claim_8 (V : BinAlg) (hV : V.Valid) (ε δ : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (hδ : 0 < δ ∧ δ ≤ 1) (J : Type) [Fintype J] [DecidableEq J] (ψs : J → Bits V.h → ℂ) (e : J → ℝ)
    (horth : OrthonormalFam ψs) (hcard : Fintype.card J = 2 ^ V.h)
    (heig : ∀ j, V.op *ᵥ ψs j = (e j : ℂ) • ψs j) :
    let t := veT ε δ
    let qj := fun j => e j / 2 + 1 / 4
    (∀ α : J → ℂ, IsUnitVec (∑ j, α j • ψs j) → ∀ p : ℝ,
      veProb V ε δ (proj (∑ j, α j • ψs j)) (fun p' => p' = p) =
        ∑ j, ‖α j‖ ^ 2 * ∑ X ∈ Finset.range (2 * t + 1),
          if (X : ℝ) / t - 1 / 2 = p then binomPMF (2 * t) (qj j) X else 0) ∧
    (∀ j, ∑ X ∈ Finset.range (2 * t + 1), binomPMF (2 * t) (qj j) X * ((X : ℝ) / t - 1 / 2) = e j) ∧
    (∀ j, (∑ X ∈ Finset.range (2 * t + 1),
        if ε / 3 ≤ |(X : ℝ) / t - 1 / 2 - e j| then binomPMF (2 * t) (qj j) X else 0) ≤
          2 * Real.exp (-(t * ε ^ 2 / 9)) ∧ 2 * Real.exp (-(t * ε ^ 2 / 9)) ≤ δ / 8) ∧
    (∀ j, veResetFail V ε δ (proj (ψs j)) ≤ (5 / 8 : ℝ) ^ t ∧ (5 / 8 : ℝ) ^ t ≤ δ / 8) := by sorry

end QCatCVQC

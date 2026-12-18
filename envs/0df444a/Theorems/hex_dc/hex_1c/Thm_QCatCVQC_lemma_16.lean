-- Prove2me | Theorems.hex_dc.hex_1c.Thm_QCatCVQC_lemma_16
-- name    : QCatCVQC.lemma_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:04.36578+00:00
-- url     : https://prove2.me/theorems/dc1c1b38-de32-5c1c-9f87-e227f239cb91
-- title:
--   Lemma 16 — decomposition from a ValEst guarantee
-- statement:
--   Let $\rho$ satisfy $\Pr[p\ge p^*:(p,\rho')\leftarrow\mathsf{ValEst}^V(\rho,\epsilon,\delta)]\ge1-\gamma$ for some $p^*\in[0,1]$. Then $\rho=q_{\mathrm{good}}\rho_{\mathrm{good}}+q_{\mathrm{bad}}\rho_{\mathrm{bad}}$, a mixture of two orthogonal states with $q_{\mathrm{bad}}\le\sqrt\gamma$, and $\rho_{\mathrm{good}}$ is a convex combination of pure states with
--
--   $$\Pr[\mathrm{Accept}\leftarrow V(|\psi\rangle)]\ge p^*-\tfrac32\sqrt\gamma.$$
--
--   Differences from the source:
--   - encoding: ValEst of [CMSZ22] → the procedure recalled in the proof of Lemma 15 (QCatCVQC.Repair_Defs), discarding R and T; reason: the paper's own description; its 'R'' is a typo
--   - reading: q_good ρ_good with q_good = 0 → the zero-weight state is unconstrained; reason: the proof divides by q_good
--   - encoding: γ → hypothesis γ ≥ 0; reason: √γ is real only for γ ≥ 0
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, pp. 81-82 (PDF 84-85), Lemma 16

import Mathlib
import Definitions.hex_e8.hex_02.Def_QCatCVQC_Repair_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Lemma 16** (arXiv:2602.09282v2, pp. 81–82, PDF 84–85). Let `ρ` be a state with
`Pr[p ≥ p* : (p, ρ') ← ValEst^V(ρ, ε, δ)] ≥ 1 − γ` for some `p* ∈ [0, 1]`. Then
`ρ = q_good ρ_good + q_bad ρ_bad`, a mixture over two orthogonal mixed states with `q_bad ≤ √γ`, and
`ρ_good` admits a convex decomposition into pure states `|ψ⟩` with
`Pr[Accept ← V(|ψ⟩)] ≥ p* − (3/2)√γ`. -/
theorem lemma_16 (V : BinAlg) (hV : V.Valid) (ε δ : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (hδ : 0 < δ ∧ δ ≤ 1) (ρ : Matrix (Bits V.h) (Bits V.h) ℂ) (hρ : IsDensity ρ) (ps γ : ℝ)
    (hps : 0 ≤ ps ∧ ps ≤ 1) (hγ : 0 ≤ γ) (hest : 1 - γ ≤ veProb V ε δ ρ (fun p => ps ≤ p)) :
    GoodBadDecomp ρ V.op (Real.sqrt γ) (ps - 3 / 2 * Real.sqrt γ) := by sorry

end QCatCVQC

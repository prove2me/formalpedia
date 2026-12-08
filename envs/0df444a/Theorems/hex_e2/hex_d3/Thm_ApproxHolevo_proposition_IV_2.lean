-- Prove2me | Theorems.hex_e2.hex_d3.Thm_ApproxHolevo_proposition_IV_2
-- name    : ApproxHolevo.proposition_IV_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:16:05.523485+00:00
-- url     : https://prove2.me/theorems/e2d38d5f-0fb7-5f65-866d-0d3681fceec3
-- title:
--   Proposition IV.2: $\mathrm{cov}_{\mathbf P}(\mathcal A_p)=p/2$
-- statement:
--   For the amplitude damping channel $\mathcal A_p$ with $p\in[0,1]$, the covariance parameter with respect to the Pauli group $\mathbf P$ (acting on input and output) is $\mathrm{cov}_{\mathbf P}(\mathcal A_p)=\frac12\|\mathcal A_p-(\mathcal A_p)_{\mathbf P}\|_\diamond=\frac p2$ (Eq. (29)).
--
--   Differences from the source:
--   - reading: cov_P(A_p), the smallest ε ≥ 0 with ½‖A_p − (A_p)_P‖⋄ ≤ ε (Definition III.4) → ½‖A_p − (A_p)_P‖⋄; reason: the smallest such ε is the distance itself
--   - encoding: the "projective" Pauli group P acting on input and output → the twirl (1/4) Σ_{σ ∈ {1,X,Y,Z}} σ† A_p(σ · σ†) σ; reason: footnote 1: phases drop out under conjugation
--   - encoding: ‖Φ‖⋄ = max over X_{A′A} of ‖(id ⊗ Φ)X‖₁/‖X‖₁ → real sSup of the ratios over nonzero X with reference A′ = A, unhalved; reason: for a linear map the ratios are bounded and the maximum is attained
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, Proposition IV.2, p. 13

import Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels
import Definitions.hex_d0.hex_32.Def_ApproxHolevo_Covariance
import Definitions.hex_5f.hex_a5.Def_ApproxHolevo_QubitChannels

set_option autoImplicit false

namespace ApproxHolevo

open Matrix MeasureTheory
open scoped ComplexOrder

/-- **Proposition IV.2**, arXiv:1709.01111v3, p. 13. The covariance parameter of the amplitude
damping channel `A_p`, `p ∈ [0, 1]`, with respect to the Pauli group `P` (on input and output) is
`cov_P(A_p) = ½‖A_p − (A_p)_P‖⋄ = p/2` (Eq. (29)). -/
theorem proposition_IV_2 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    covParam (ampDamp p) (twirlP (ampDamp p)) = p / 2 := by sorry

end ApproxHolevo

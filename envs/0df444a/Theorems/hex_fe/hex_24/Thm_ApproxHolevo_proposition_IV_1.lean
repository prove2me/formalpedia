-- Prove2me | Theorems.hex_fe.hex_24.Thm_ApproxHolevo_proposition_IV_1
-- name    : ApproxHolevo.proposition_IV_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:16:16.320483+00:00
-- url     : https://prove2.me/theorems/fe2442e3-6fa3-50c3-b8a2-bf71ab0ef655
-- title:
--   Proposition IV.1: $\|\mathrm{id}-\mathcal A_p\|_\diamond=2p$ for $p\in[0,1]$
-- statement:
--   For $p\in[0,1]$, the (unhalved) diamond norm of the difference between the identity channel and the amplitude damping channel $\mathcal A_p$ of (28) is $\|\mathrm{id}-\mathcal A_p\|_\diamond=2p$.
--
--   Differences from the source:
--   - encoding: ‖Φ‖⋄ = max over X_{A′A} of ‖(id ⊗ Φ)X‖₁/‖X‖₁ → real sSup of the ratios over nonzero X with reference A′ = A, unhalved; reason: for a linear map the ratios are bounded and the maximum is attained
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, Proposition IV.1, p. 13

import Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels
import Definitions.hex_5f.hex_a5.Def_ApproxHolevo_QubitChannels

set_option autoImplicit false

namespace ApproxHolevo

open Matrix MeasureTheory
open scoped ComplexOrder

/-- **Proposition IV.1**, arXiv:1709.01111v3, p. 13. For `p ∈ [0, 1]`, `‖id − A_p‖⋄ = 2p`
(unhalved diamond norm; `A_p` the amplitude damping channel (28)). -/
theorem proposition_IV_1 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    dnorm ((id : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) - ampDamp p) = 2 * p := by sorry

end ApproxHolevo

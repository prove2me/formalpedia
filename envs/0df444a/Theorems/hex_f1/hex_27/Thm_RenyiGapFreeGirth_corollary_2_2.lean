-- Prove2me | Theorems.hex_f1.hex_27.Thm_RenyiGapFreeGirth_corollary_2_2
-- name    : RenyiGapFreeGirth.corollary_2_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:43.950661+00:00
-- url     : https://prove2.me/theorems/f127f4d7-71c8-555a-a5f2-18ca47fc60d5
-- title:
--   Corollary 2.2 (An eight-output-qubit von Neumann example): $\Delta_1(\Phi_*;\Omega_{2^{N_*}})>1/1024$
-- statement:
--   The matrices in (105) and (129) prescribe a real algebraic channel of the form (2), $\Phi_*:M_{2^{N_*}}(\mathbb C)\to M_{256}(\mathbb C)$, $N_*=37608898$, whose standard Bell input satisfies
--   $$2H_{\min,1}(\Phi_*)-H_1(\Phi_*^{\otimes2}(\Omega_{2^{N_*}}))>\frac1{1024}.\qquad(5)$$
--
--   Differences from the source:
--   - encoding: H_min,p(Φ) as a minimum over D(C^n) → infimum (sInf) of the output-entropy set over all states; reason: the set is nonempty and bounded below by 0, so its infimum is the minimum the paper says is attained
--   - encoding: Φ_* : M_{2^{N_*}}(C) → M_256(C) → input index type legs → V_{m_*} with cardinality 2^{37608898}; output index type S (r = 1) with 256 elements; both cardinalities are conclusions; reason: the construction's own bases
--   - encoding: σ_d through the basis (114) of A_D → uniform measure on the unit sphere of ℝ^{ordered pairs s≠t}, mapped by A_st = ((x_st+x_ts)+i(x_st−x_ts))/2; reason: another orthonormal basis of A_D; the uniform measure on the HS sphere does not depend on the basis
--   - encoding: F real symmetric, computed by (124) → F computed as a complex matrix; the channel uses F.map Complex.re; reason: the item asserts that F has zero imaginary part, so both agree
--   - encoding: channel = completely positive trace-preserving linear map → IsLinearMap, positive semidefinite Choi matrix, trace preserving; reason: Choi criterion for complete positivity in finite dimensions
--   - encoding: a channel "with real algebraic entries" → HasRealAlgEntries: every Choi coefficient [Φ(E_ij)]_st has zero imaginary part and real part algebraic over ℚ; reason: these coefficients are the entries of the channel in the fixed matrix-unit bases
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Corollary 2.2, p. 4

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_a7.hex_be.Def_RenyiGapFreeGirth_Filter

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-- **Corollary 2.2 (An eight-output-qubit von Neumann example)**, arXiv:2610.06533v1, p. 4.
The matrices (105) and (129) prescribe a real algebraic channel
`Φ_* : M_{2^{N_*}}(ℂ) → M_{256}(ℂ)`, `N_* = 37608898`, of the form (2), whose standard Bell input
satisfies `2H_min,1(Φ_*) − H₁(Φ_*^{⊗2}(Ω_{2^{N_*}})) > 1/1024` (5). -/
theorem corollary_2_2 :
    IsChannel PhiStar ∧ HasRealAlgEntries PhiStar ∧
    (∀ s, ∃ σ : Equiv.Perm (InVN mstar), WVN mstar s = σ.permMatrix ℝ) ∧
    (∀ i j, IsRealAlg (Fstar i j)) ∧
    (Fstar.map Complex.re)ᵀ = Fstar.map Complex.re ∧
    (Fstar.map Complex.re).PosSemidef ∧ (1 - Fstar.map Complex.re).PosSemidef ∧
    Fintype.card (InVN mstar) = 2 ^ 37608898 ∧ Fintype.card (Br 64 2 1) = 256 ∧
    (1 : ℝ) / 1024 < gap PhiStar ((1 : ℝ) : WithTop ℝ) := by sorry

end RenyiGapFreeGirth

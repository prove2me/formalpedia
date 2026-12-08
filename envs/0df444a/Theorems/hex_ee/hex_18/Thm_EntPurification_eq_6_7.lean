-- Prove2me | Theorems.hex_ee.hex_18.Thm_EntPurification_eq_6_7
-- name    : EntPurification.eq_6_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:40.652329+00:00
-- url     : https://prove2.me/theorems/ee184b20-7e10-5409-96cc-60c8d8f6ac12
-- title:
--   Eqs. (6)-(7): $E_p$ as a minimum over unitaries on $A'B'$ and over local TCP maps on $B'$
-- statement:
--   Let $\rho$ be a density matrix on $A\otimes B$ with standard purification $|\psi_s\rangle$ (Eq. (5)) and $\mu_{BB'}(\rho)=\mathrm{Tr}_{AA'}|\psi_s\rangle\langle\psi_s|$ (Eq. (8)). Then
--   $$E_p(\rho)=\inf_{U_{A'B'}}E\big((I_{AB}\otimes U_{A'B'})|\psi_s\rangle\big)\quad(6)$$
--   over all finite purifying spaces $A'\ni|0\rangle$, $B'\supseteq$ the eigenvalue labels of $\rho$, and unitaries $U_{A'B'}$, and
--   $$E_p(\rho)=\inf_{\Lambda_{B'}}S\big((I_B\otimes\Lambda_{B'})(\mu_{BB'}(\rho))\big)\quad(7)$$
--   over all TCP maps $\Lambda_{B'}$ from $B'$ to any finite output system.
--
--   Differences from the source:
--   - reading: min over U_{A′B′} in Eq. (6), the dimensions of A′, B′ unspecified → inf over a, b : ℕ and unitaries on Fin (a+1) × ((A × B) ⊕ Fin b), |ψ_s⟩ embedded via |0⟩_{A′} and the inclusion of the eigenvalue labels A × B into B′; reason: "every purification of ρ can be written as (I ⊗ U)|ψ_s⟩" needs A′B′ to contain |ψ_s⟩; every finite A′ ∋ 0, B′ ⊇ labels has this form up to relabelling
--   - encoding: min over all TCP maps Λ_{B′} (Eq. (7)) → inf over c : ℕ and Kraus-form channels Λ : QChannel (A × B) (Fin c); reason: every finite output is Fin c up to relabelling; min vs inf: attainment is Lemma 1
--   - encoding: Ep(ρ) = min over purifications ψ ∈ H_{AA′} ⊗ H_{BB′} of E(ψ) (Eq. (4)) → Ep ρ = sInf over all a, b : ℕ and unit vectors ψ on (A × Fin a) × (B × Fin b) with Tr_{A′B′}|ψ⟩⟨ψ| = ρ of S(Tr_{AA′}|ψ⟩⟨ψ|); reason: every finite purifying system is Fin a up to relabelling, which does not change the entropy; attainment of the minimum is the separate Lemma 1; the set is nonempty for a density matrix and bounded below by 0
--   - encoding: finite-dimensional Hilbert spaces H_dA ⊗ H_dB, operators and vectors on them → finite index types A, B; operators Matrix (A × B) (A × B) ℂ (Kronecker order), vectors A × B → ℂ, density matrices WildeQIT.IsDensityOperator, channels Kraus-form WildeQIT.QChannel; reason: every finite-dimensional Hilbert space with a basis is ℂ^A; every TCP map has a Kraus form
-- source:
--   arXiv:quant-ph/0202044v3, Eqs. (6)-(7) (Ep as minimal entropy under a local TCP map), p. 2

import Mathlib
import Definitions.hex_1b.hex_82.Def_EntPurification_Measures
import Definitions.hex_ef.hex_a6.Def_EntPurification_LOq

/-!
Terhal, Horodecki, Leung, DiVincenzo, *The entanglement of purification*,
arXiv:quant-ph/0202044v3, Eqs. (6)-(7), pp. 2-3.
-/

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ENNReal

namespace EntPurification

open WildeQIT

/-- **Eqs. (6)-(7)** (pp. 2-3). With `|ψ_s⟩` the standard purification (Eq. (5)) of `ρ` and
`µ_{BB'}(ρ) = Tr_{AA'} |ψ_s⟩⟨ψ_s|` (Eq. (8)):
(6) `Ep(ρ)` is the infimum, over purifying spaces `A' = Fin (a+1)` (containing `|0⟩`) and
`B' = (A × B) ⊕ Fin b` (containing the eigenvalue index of `ρ`) and over unitaries `U_{A'B'}`, of
`E((I_{AB} ⊗ U_{A'B'}) |ψ_s⟩)`;
(7) `Ep(ρ)` is the infimum, over TCP maps `Λ_{B'}` from `B'` to any finite output `Fin c`, of
`S((I_B ⊗ Λ_{B'})(µ_{BB'}(ρ)))`. -/
theorem eq_6_7 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityOperator ρ) :
    Ep ρ = sInf {s : ℝ | ∃ (a b : ℕ)
        (U : Matrix (Fin (a + 1) × ((A × B) ⊕ Fin b)) (Fin (a + 1) × ((A × B) ⊕ Fin b)) ℂ),
        U ∈ Matrix.unitaryGroup (Fin (a + 1) × ((A × B) ⊕ Fin b)) ℂ ∧
        s = entanglement (applyPrimes U (stdPurifEmb hρ.1.isHermitian a b))} ∧
    Ep ρ = sInf {s : ℝ | ∃ (c : ℕ) (Λ : QChannel (A × B) (Fin c)),
        s = S (chanB Λ (muBB hρ.1.isHermitian))} := by sorry

end EntPurification

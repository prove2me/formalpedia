-- Prove2me | Theorems.hex_e7.hex_ef.Thm_QCloneFan_eq_275
-- name    : QCloneFan.eq_275
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:17:55.334716+00:00
-- url     : https://prove2.me/theorems/e7ef8a01-4851-5b09-b28a-512ac49a583e
-- title:
--   Eqs. (270)-(275) — 1 → M telecloning outputs Werner's optimal state (corrected: d[M] in (270))
-- statement:
--   For `d ≥ 2`, `M = 1 + k` receivers and a unit `|ψ⟩ = Σ_j α_j|j⟩`: with the resource (270) `|ξ⟩ = d[M]^{-1/2} Σ_v |ξ_v^M⟩_{PA}|ξ_v^M⟩_C` (sum over the symmetric basis of `M` qudits; port `P` and `M − 1` ancillas `A` on one side, receivers `C` on the other; `d[M] = C(M+d−1, M)`, the printed `C^N_{N+d−1}` read as `C^M_{M+d−1}`), `|φ_j⟩ = √d (⟨j|_P ⊗ I)|ξ⟩` and `|φ⟩ = Σ_j α_j|φ_j⟩`, the receivers' state is (275) `ρ_C = Tr_A|φ⟩⟨φ| = (d[1]/d[M]) s_M(|ψ⟩⟨ψ| ⊗ I^{⊗(M−1)}) s_M`, Werner's optimal `1 → M` output (57).
--
--   Differences from the source:
--   - correction: (270) d[M] = C^N_{N+d−1} → d[M] = C(M+d−1, M) (symDimension d M); reason: the resource is normalized by the dimension of the symmetric subspace of M qudits; N does not occur in the 1 → M scheme
--   - encoding: the symmetric basis |ξ^M_k⟩ and the port/ancilla/receiver registers → symState over occupation vectors; port first, then the M − 1 ancillas; receivers Fin (1+k) → Fin d; reason: the same orthonormal basis of the symmetric subspace
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. VII.B, Eqs. (270)-(275), p. 61

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. VII.B, Eqs. (270)-(275)** (arXiv:1301.2956v4, pp. 60-61; Murao et al. telecloning).
For `d ≥ 2`, `M = 1 + k` receivers and a unit `|ψ⟩ = Σ_j α_j|j⟩`: with the resource (270)
`|ξ⟩ = d[M]^{-1/2} Σ_v |ξ_v^M⟩_{PA}|ξ_v^M⟩_C` (sum over the symmetric basis of `M` qudits; port `P`
and `M − 1` ancillas `A` on one side, receivers `C` on the other; `d[M] = C(M+d−1, M)`, the printed
`C^N_{N+d−1}` read as `C^M_{M+d−1}`), `|φ_j⟩ = √d (⟨j|_P ⊗ I)|ξ⟩` and `|φ⟩ = Σ_j α_j|φ_j⟩`, the receivers'
state is (275) `ρ_C = Tr_A|φ⟩⟨φ| = (d[1]/d[M]) s_M(|ψ⟩⟨ψ| ⊗ I^{⊗(M−1)}) s_M`, Werner's optimal
`1 → M` output (57). -/
theorem eq_275 (d k : ℕ) (hd : 2 ≤ d) (α : Fin d → ℂ) (hα : IsUnitVec α) :
    let dM := MixedCloning.Optimal.symDimension d (1 + k)
    let ξ : (Fin (1 + k) → Fin d) → (Fin (1 + k) → Fin d) → ℂ := fun y z =>
      ((Real.sqrt dM)⁻¹ : ℂ) *
        ∑ v ∈ Finset.Nat.antidiagonalTuple d (1 + k), symState (1 + k) v y * symState (1 + k) v z
    let φ : Fin d → (Fin k → Fin d) → (Fin (1 + k) → Fin d) → ℂ := fun j a z =>
      (Real.sqrt d : ℂ) * ξ (Fin.append (fun _ : Fin 1 => j) a) z
    let Φ : (Fin k → Fin d) → (Fin (1 + k) → Fin d) → ℂ := fun a z => ∑ j, α j * φ j a z
    let ρC : Matrix (Fin (1 + k) → Fin d) (Fin (1 + k) → Fin d) ℂ :=
      Matrix.of fun z z' => ∑ a, Φ a z * conj (Φ a z')
    ρC = wernerOut d 1 k α := by sorry

end QCloneFan

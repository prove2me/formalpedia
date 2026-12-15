-- Prove2me | Theorems.hex_f5.hex_46.Thm_CovariantLearning_lemma_19
-- name    : CovariantLearning.lemma_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:58:11.518706+00:00
-- url     : https://prove2.me/theorems/f546234e-aed4-55e9-ac8b-968343501dd4
-- title:
--   Lemma 19 — the digital occupation encoding of the |+⟩-padded input equals beam splitters on the optical encoding
-- statement:
--   **Lemma 19** (combined occupation encoding and beam splitters), arXiv:2609.39280v1, p. 47. On `Sym^t(ℂ^q)`, `B_{t,2q} V_+^{⊗t} = U_BS^{⊗q} V_vac B_{t,q}`, and `B_{t,2q} V_+^{⊗t} |D^{(t)}_n⟩ = Σ_{0 ≤ m_i ≤ n_i} √(2^{-t} Π_i binom(n_i, m_i)) ⊗_i |m_i, n_i - m_i⟩` (Eq. (307)).
--
--   Differences from the source:
--   - encoding: isometries between Sym^t(ℂ^q) and Fock sectors with q pairs of modes (A_{i,0}, A_{i,1}) → matrices on the total-occupation-t sectors, mode (i,1) next to mode (i,0); U_BS by its matrix elements in the convention U_BS a†U_BS† = (A†+B†)/√2, U_BS b†U_BS† = (A†−B†)/√2, U_BS|0,0⟩ = |0,0⟩; reason: finite-dimensional Fock sectors suffice; the convention is the paper's (B = (a−b)/√2)
-- source:
--   arXiv:2609.39280v1, Lemma 19, p. 47

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_75.hex_bd.Def_CovariantLearning_Bosonic

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Lemma 19** (combined occupation encoding and beam splitters), arXiv:2609.39280v1, p. 47. On
`Sym^t(ℂ^q)`, `B_{t,2q} V_+^{⊗t} = U_BS^{⊗q} V_vac B_{t,q}`, and
`B_{t,2q} V_+^{⊗t} |D^{(t)}_n⟩ = Σ_{0 ≤ m_i ≤ n_i} √(2^{-t} Π_i binom(n_i, m_i)) ⊗_i |m_i, n_i - m_i⟩`
(Eq. (307)). -/
theorem lemma_19 (t q : ℕ) :
    (∀ v ∈ symSubspace t (Fin q),
      (Bocc t (Fin q × Fin 2) * VplusT t q) *ᵥ v =
        (UBSq t q * Vvac t q * Bocc t (Fin q)) *ᵥ v) ∧
    (∀ n : Occ t (Fin q),
      (Bocc t (Fin q × Fin 2) * VplusT t q) *ᵥ dicke n = fun m : Occ t (Fin q × Fin 2) =>
        if ∀ i, (m.1 (i, 0) : ℕ) + m.1 (i, 1) = n.1 i then
          (Real.sqrt ((2 : ℝ)⁻¹ ^ t * ∏ i, ((n.1 i : ℕ).choose (m.1 (i, 0)) : ℝ)) : ℂ)
        else 0) := by sorry

end CovariantLearning

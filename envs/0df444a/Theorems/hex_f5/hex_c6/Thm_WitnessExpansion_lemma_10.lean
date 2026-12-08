-- Prove2me | Theorems.hex_f5.hex_c6.Thm_WitnessExpansion_lemma_10
-- name    : WitnessExpansion.lemma_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:55:33.97925+00:00
-- url     : https://prove2.me/theorems/f5c61045-94ee-527e-ad02-f7d48e25d6e3
-- title:
--   Lemma 10 — sector data of $|\eta_r\rangle\langle\eta_r|$
-- statement:
--   For $r\in\{0,1,2,3\}$ and $n=4+r$: $\sum_\ell B_\ell(|\eta_r\rangle\langle\eta_r|)z^\ell=P_r[z]$ and $\sum T_{\ell_1,\ell_2,\ell_3}(|\eta_r\rangle\langle\eta_r|)x^{\ell_1}y^{\ell_2}z^{\ell_3}=T_r[x,y,z]$ (F96), with $P_r$, $T_r$ of (F97)-(F99) and $\mathrm{Sym}$ of Definition 5.
--
--   Differences from the source:
--   - encoding: Majorana indices 1, …, 2n; n modes as n qubits → Fin (2n) (0-based) with the published FermiCap.Gaussian.majorana; basis Fin n → Fin 2; reason: index shift and relabelling
--   - encoding: generating functions Σ B_ℓ z^ℓ and Σ T_{ℓ1ℓ2ℓ3} x^{ℓ1}y^{ℓ2}z^{ℓ3} → genB n A : ℝ[X] (ℓ ≤ n) and genT n A : MvPolynomial (Fin 3) ℂ over ℓ1+ℓ2+ℓ3 ≤ n; reason: the polynomial identities are the coefficientwise statements; T is complex-valued by (F39)
--   - encoding: P_n, |η_r⟩⟨η_r|, P_4^{⊗m} (87)-(88), (F17)-(F18) → seedProj n; reason: seedProj (4+r) = |η_r⟩⟨η_r| and seedProj (4m) = P_4^{⊗m} by construction
-- source:
--   arXiv:2606.27105v1, Lemma 10, p. 64

import Mathlib
import Definitions.hex_1d.hex_33.Def_WitnessExpansion_Fermion

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion

open FermiCap.Gaussian


/-- **Lemma 10** (function for `|η_r⟩⟨η_r|`), arXiv:2606.27105v1, p. 64. For `r ∈ {0,1,2,3}` and
`n = 4 + r` (so `P_n = |η_r⟩⟨η_r|`), `Σ_ℓ B_ℓ(|η_r⟩⟨η_r|)z^ℓ = P_r[z]` and
`Σ T_{ℓ₁,ℓ₂,ℓ₃}(|η_r⟩⟨η_r|)x^{ℓ₁}y^{ℓ₂}z^{ℓ₃} = T_r[x,y,z]` (F96), with `P_r`, `T_r` of
(F97)-(F99). -/
theorem lemma_10 (r : ℕ) (hr : r < 4) :
    genB (4 + r) (seedProj (4 + r)) = polyPr r ∧ genT (4 + r) (seedProj (4 + r)) = polyTr r := by sorry

end WitnessExpansion

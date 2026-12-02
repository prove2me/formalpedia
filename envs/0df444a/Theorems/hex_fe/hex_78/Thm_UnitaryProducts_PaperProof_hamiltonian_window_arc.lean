-- Prove2me | Theorems.hex_fe.hex_78.Thm_UnitaryProducts_PaperProof_hamiltonian_window_arc
-- name    : UnitaryProducts.PaperProof.hamiltonian_window_arc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:50:53.219262+00:00
-- url     : https://prove2.me/theorems/fe78d9b8-cd44-53a8-890c-8f027a185ed3
-- title:
--   Paper Proof: hamiltonian window arc
-- statement:
--   Section 4.3: the least eigenvalue is a continuous choice of the left endpoint.
--   The width hypothesis places every eigenvalue in that window, and spectral mapping
--   places the exponential in its image arc.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorProducts.lean#L131-L156
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorProducts.lean#L131-L156

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_5d.hex_ce.Def_UnitaryProducts_PaperProof_UnifiedProducts
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.hamiltonian_window_arc [NeZero d] (H : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H)
    (hc : ContinuousOn H (Icc (0 : ℝ) 1)) {w : ℝ}
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q,
      |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) :
    ContinuousOn (fun s ↦ spectralBottom (H s)) (Icc (0 : ℝ) 1) ∧
    (∀ s (hs : s ∈ Icc (0 : ℝ) 1) i,
      (hH s hs).eigenvalues i ∈ Icc (spectralBottom (H s)) (spectralBottom (H s) + w)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (evol (H s) 1),
      ∃ α ∈ Icc (spectralBottom (H s)) (spectralBottom (H s) + w),
        z = Complex.exp (-I * (α : ℂ))) := by sorry

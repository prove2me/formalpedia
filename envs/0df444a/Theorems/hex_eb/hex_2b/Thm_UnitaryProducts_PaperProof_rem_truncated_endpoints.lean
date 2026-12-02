-- Prove2me | Theorems.hex_eb.hex_2b.Thm_UnitaryProducts_PaperProof_rem_truncated_endpoints
-- name    : UnitaryProducts.PaperProof.rem_truncated_endpoints
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:35:55.981497+00:00
-- url     : https://prove2.me/theorems/eb2b361f-61dd-5d03-a670-e5f6264f0c16
-- title:
--   Paper Proof: rem truncated endpoints
-- statement:
--   Remark 3.8: at both endpoints, Weyl gives the spectral collar, separation
--   from the band hull, and equal projector ranks. The full and directed projector
--   distances agree and satisfy Davis–Kahan; the leakage difference is bounded by
--   the evolution error plus both endpoint bounds.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RemTruncatedEndpoints.lean#L161-L247
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RemTruncatedEndpoints.lean#L161-L247

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_1a.hex_06.Def_UnitaryProducts_PaperProof_ThmTransfer
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_3e.hex_ba.Def_UnitaryProducts_PaperProof_RemTruncatedEndpoints
public import Theorems.hex_83.hex_05.Thm_UnitaryProducts_PaperProof_ex_truncation_bits
public import Theorems.hex_da.hex_0d.Thm_UnitaryProducts_PaperProof_scalarEntryMap_and_error_isHermitian

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators
open Set UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.rem_truncated_endpoints {H U : ℝ → 𝕄} {T : ℝ}
    (hT : 0 < T) (hH : IsTimeDepHamiltonian H)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    {S₀ S₁ : Finset (Fin d)}
    (hS₀ : IsBand (hH 0 ⟨le_rfl, zero_le_one⟩) S₀)
    (hS₁ : IsBand (hH 1 ⟨zero_le_one, le_rfl⟩) S₁)
    (k : ℕ)
    (he₀ : ‖H 0 - (truncation k).2.2.1 (H 0)‖ < bandGap _ hS₀ / 2)
    (he₁ : ‖H 1 - (truncation k).2.2.1 (H 1)‖ < bandGap _ hS₁ / 2) (W : 𝕄) :
    let ε₀ := ‖H 0 - ((truncation k).2.2.1 (H 0))‖
    let ε₁ := ‖H 1 - ((truncation k).2.2.1 (H 1))‖
    let Γ₀ := bandGap _ hS₀
    let Γ₁ := bandGap _ hS₁
    let a₀ := S₀.inf' hS₀.1 (hH 0 ⟨le_rfl, zero_le_one⟩).eigenvalues
    let b₀ := S₀.sup' hS₀.1 (hH 0 ⟨le_rfl, zero_le_one⟩).eigenvalues
    let a₁ := S₁.inf' hS₁.1 (hH 1 ⟨zero_le_one, le_rfl⟩).eigenvalues
    let b₁ := S₁.sup' hS₁.1 (hH 1 ⟨zero_le_one, le_rfl⟩).eigenvalues
    let P₀ := UnitaryProducts.windowProj ((a₀ + b₀) / 2) ((b₀ - a₀) / 2) (H 0)
    let P₁ := UnitaryProducts.windowProj ((a₁ + b₁) / 2) ((b₁ - a₁) / 2) (H 1)
    let P'₀ := UnitaryProducts.windowProj ((a₀ + b₀) / 2) ((b₀ - a₀) / 2 + ε₀)
      ((truncation k).2.2.1 (H 0))
    let P'₁ := UnitaryProducts.windowProj ((a₁ + b₁) / 2) ((b₁ - a₁) / 2 + ε₁)
      ((truncation k).2.2.1 (H 1))
    let hD₀ := (scalarEntryMap_and_error_isHermitian _ (ex_truncation_bits (d := d) k).1
      (hH 0 ⟨le_rfl, zero_le_one⟩)).1
    let hD₁ := (scalarEntryMap_and_error_isHermitian _ (ex_truncation_bits (d := d) k).1
      (hH 1 ⟨zero_le_one, le_rfl⟩)).1
    ‖P₀ - P'₀‖ ≤ ε₀ / (Γ₀ - ε₀) ∧
    ‖P₁ - P'₁‖ ≤ ε₁ / (Γ₁ - ε₁) ∧
    (∀ i, i ∈ S₀ ↔ hD₀.eigenvalues i ∈ Icc (a₀ - ε₀) (b₀ + ε₀)) ∧
    (∀ i, i ∈ S₁ ↔ hD₁.eigenvalues i ∈ Icc (a₁ - ε₁) (b₁ + ε₁)) ∧
    (∀ i, i ∉ S₀ → ∀ x ∈ Icc a₀ b₀,
      Γ₀ ≤ |(hH 0 ⟨le_rfl, zero_le_one⟩).eigenvalues i - x| ∧
      Γ₀ - ε₀ ≤ |hD₀.eigenvalues i - x|) ∧
    (∀ i, i ∉ S₁ → ∀ x ∈ Icc a₁ b₁,
      Γ₁ ≤ |(hH 1 ⟨zero_le_one, le_rfl⟩).eigenvalues i - x| ∧
      Γ₁ - ε₁ ≤ |hD₁.eigenvalues i - x|) ∧
    ε₀ < Γ₀ - ε₀ ∧ ε₁ < Γ₁ - ε₁ ∧
    (∀ i, |(hH 0 ⟨le_rfl, zero_le_one⟩).eigenvalues i - hD₀.eigenvalues i| ≤ ε₀) ∧
    (∀ i, |(hH 1 ⟨zero_le_one, le_rfl⟩).eigenvalues i - hD₁.eigenvalues i| ≤ ε₁) ∧
    Module.finrank ℂ ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) P₀).toLinearMap.range =
      Module.finrank ℂ ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) P'₀).toLinearMap.range ∧
    Module.finrank ℂ ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) P₁).toLinearMap.range =
      Module.finrank ℂ ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) P'₁).toLinearMap.range ∧
    (‖P₀ - P'₀‖ = ‖(1 - P'₀) * P₀‖ ∧ ‖(1 - P'₀) * P₀‖ ≤ ε₀ / (Γ₀ - ε₀)) ∧
    (‖P₁ - P'₁‖ = ‖(1 - P'₁) * P₁‖ ∧ ‖(1 - P'₁) * P₁‖ ≤ ε₁ / (Γ₁ - ε₁)) ∧
    |‖(1 - P'₁) * W * P'₀‖ - ‖(1 - P₁) * U T * P₀‖| ≤
      ‖W - U T‖ + ε₀ / (Γ₀ - ε₀) + ε₁ / (Γ₁ - ε₁) := by sorry

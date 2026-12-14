-- Prove2me | Theorems.hex_e4.hex_c7.Thm_SymBreakQGT_theorem_H_8
-- name    : SymBreakQGT.theorem_H_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:56:33.650168+00:00
-- url     : https://prove2.me/theorems/e4c71f96-5712-5760-b12d-e8400a7086e1
-- title:
--   Theorem H.8 — real symplectic realization criterion: ∃ real X, XA₁ = A₂, V₂ + iΩ₂ ≥ X(V₁ + iΩ₁)Xᵀ ⇔ inverse inequalities ∀t ∈ (−1,1)
-- statement:
--   **Theorem H.8** (real symplectic realization criterion; arXiv:2609.11926v3, SM p. 40). For `i = 1, 2`
--   let `V_i, Ω_i ∈ ℝ^{m_i×m_i}` with `V_i = V_iᵀ > 0`, `Ω_iᵀ = −Ω_i`, `V_i + iΩ_i ≥ 0` (H.73), and
--   `A_i ∈ ℝ^{m_i×p}`. Then: there is a real `X ∈ ℝ^{m₂×m₁}` with `X A₁ = A₂` and
--   `V₂ + iΩ₂ ≥ X(V₁ + iΩ₁)Xᵀ` iff `A₁ᵀ(V₁ + itΩ₁)⁻¹A₁ ≥ A₂ᵀ(V₂ + itΩ₂)⁻¹A₂` for all `t ∈ (−1, 1)`.
--
--   Differences from the source:
--   - encoding: V_i = V_iᵀ > 0 → V_i.PosDef (real symmetric positive definite); reason: Matrix.PosDef includes symmetry
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Theorem H.8, SM p. 40 (PDF 50)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Theorem H.8** (real symplectic realization criterion; arXiv:2609.11926v3, SM p. 40). For `i = 1, 2`
let `V_i, Ω_i ∈ ℝ^{m_i×m_i}` with `V_i = V_iᵀ > 0`, `Ω_iᵀ = −Ω_i`, `V_i + iΩ_i ≥ 0` (H.73), and
`A_i ∈ ℝ^{m_i×p}`. Then: there is a real `X ∈ ℝ^{m₂×m₁}` with `X A₁ = A₂` and
`V₂ + iΩ₂ ≥ X(V₁ + iΩ₁)Xᵀ` iff `A₁ᵀ(V₁ + itΩ₁)⁻¹A₁ ≥ A₂ᵀ(V₂ + itΩ₂)⁻¹A₂` for all `t ∈ (−1, 1)`. -/
theorem theorem_H_8 {m₁ m₂ p : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [Fintype p] (V₁ Ω₁ : Matrix m₁ m₁ ℝ) (V₂ Ω₂ : Matrix m₂ m₂ ℝ)
    (hV₁ : V₁.PosDef) (hV₂ : V₂.PosDef) (hΩ₁ : Ω₁ᵀ = -Ω₁) (hΩ₂ : Ω₂ᵀ = -Ω₂)
    (h₁ : (V₁.map (fun x : ℝ => (x : ℂ)) + Complex.I • Ω₁.map (fun x : ℝ => (x : ℂ))).PosSemidef)
    (h₂ : (V₂.map (fun x : ℝ => (x : ℂ)) + Complex.I • Ω₂.map (fun x : ℝ => (x : ℂ))).PosSemidef)
    (A₁ : Matrix m₁ p ℝ) (A₂ : Matrix m₂ p ℝ) :
    (∃ X : Matrix m₂ m₁ ℝ, X * A₁ = A₂ ∧
        (V₂.map (fun x : ℝ => (x : ℂ)) + Complex.I • Ω₂.map (fun x : ℝ => (x : ℂ)) -
          X.map (fun x : ℝ => (x : ℂ)) * (V₁.map (fun x : ℝ => (x : ℂ)) + Complex.I • Ω₁.map (fun x : ℝ => (x : ℂ))) * (X.map (fun x : ℝ => (x : ℂ)))ᵀ).PosSemidef) ↔
      ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
        ((A₁.map (fun x : ℝ => (x : ℂ)))ᵀ * (V₁.map (fun x : ℝ => (x : ℂ)) + (Complex.I * (t : ℂ)) • Ω₁.map (fun x : ℝ => (x : ℂ)))⁻¹ * A₁.map (fun x : ℝ => (x : ℂ)) -
          (A₂.map (fun x : ℝ => (x : ℂ)))ᵀ * (V₂.map (fun x : ℝ => (x : ℂ)) + (Complex.I * (t : ℂ)) • Ω₂.map (fun x : ℝ => (x : ℂ)))⁻¹ *
            A₂.map (fun x : ℝ => (x : ℂ))).PosSemidef := by sorry

end SymBreakQGT

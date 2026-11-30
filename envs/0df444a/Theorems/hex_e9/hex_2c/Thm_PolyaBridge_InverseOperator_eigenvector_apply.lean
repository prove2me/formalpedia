-- Prove2me | Theorems.hex_e9.hex_2c.Thm_PolyaBridge_InverseOperator_eigenvector_apply
-- name    : PolyaBridge.InverseOperator.eigenvector_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:04:06.509571+00:00
-- url     : https://prove2.me/theorems/e92c1752-2107-47b3-9099-38405de3c41d
-- title:
--   Inverse Operator: eigenvector apply
-- statement:
--   A nonzero inverse eigenvalue gives an eigenvalue of the actual partial
--   operator on its genuine domain.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4973-L4984
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4973-L4984

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.InverseOperator
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]
omit [CompleteSpace H]

theorem PolyaBridge.InverseOperator.eigenvector_apply (K : H →L[ℝ] H) (hKinj : Function.Injective K)
    (μ : ℝ) (hμ : μ ≠ 0) (f : H) (hf : K f = μ • f) :
    operator K ⟨f, eigenvector_mem_domain K μ hμ f hf⟩ = μ⁻¹ • f := by sorry

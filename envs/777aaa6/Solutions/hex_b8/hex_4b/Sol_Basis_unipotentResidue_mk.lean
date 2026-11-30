-- Prove2me | solution 1 for Basis.unipotentResidue_mk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T11:05:02.996587+00:00
-- url     : https://prove2.me/submissions/03c06ce9-f943-4289-b569-b01263e14155

import Definitions.hex_13.hex_d5.Def_BruhatTits_Lattice_Transvect
import Definitions.hex_e8.hex_37.Def_BruhatTits_Utils_LinearAlgebra
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Definitions.hex_5f.hex_a7.Def_BruhatTits_Lattice_Quotient
import Theorems.hex_19.hex_03.Thm_P2M_Basis_toQuotient__apply_64e19fe42c7f
import Theorems.hex_f6.hex_64.Thm_P2M_Basis_transvectResidue_apply__556496910c93
import Theorems.hex_2d.hex_40.Thm_P2M_Basis_transvectResidue_apply__d9f90c0bfc03
import Theorems.hex_49.hex_4d.Thm_P2M_Basis_unipotentResidue_apply__d6e564de5d3b
import Theorems.hex_20.hex_a8.Thm_P2M_Basis_unipotentResidue_apply__346093b846ed
import Theorems.hex_c3.hex_a0.Thm_Basis_restrictToLattice_apply
import Theorems.hex_fe.hex_25.Thm_Basis_restrict_apply
import Theorems.hex_46.hex_fb.Thm_Basis_smulGL_apply
import Theorems.hex_70.hex_86.Thm_Basis_toLinear_symm_ofLinearEquiv_mulVec
import Theorems.hex_9c.hex_e0.Thm_GL_coe_map_inv_mul_map
import Theorems.hex_09.hex_be.Thm_GL_coe_map_mul_map_inv
import Theorems.hex_de.hex_49.Thm_GL_map_apply
import Theorems.hex_ea.hex_a4.Thm_GL_map_inv_mul_map
import Theorems.hex_e3.hex_4b.Thm_GL_map_mul_map_inv
import Theorems.hex_c9.hex_70.Thm_GL_map_one
import Theorems.hex_e9.hex_95.Thm_LinearMap_GeneralLinearGroup_coe_ofLinearEquiv_bruhat2024
import Theorems.hex_58.hex_5a.Thm_Matrix_BlockTriangular_fin_two_iff
import Theorems.hex_09.hex_d2.Thm_Matrix_GeneralLinearGroup_mem_upperTriangularSubgroup_iff
import Theorems.hex_4f.hex_6b.Thm_Matrix_GeneralLinearGroup_toLin_symm_apply
import Theorems.hex_90.hex_b3.Thm_P2M_Basis_smul__apply_df6e729461ee
import Theorems.hex_f4.hex_c0.Thm_P2M_Basis_swap__apply__280e1e1cec15
import Theorems.hex_57.hex_c8.Thm_P2M_Basis_swap__apply__cd04b6b0ed1e
import Theorems.hex_b8.hex_76.Thm_P2M_Basis_swap__symm_e7ab2aa72738
import Theorems.hex_3d.hex_f8.Thm_P2M_Basis_swap_apply__293cd211b0be
import Theorems.hex_de.hex_20.Thm_P2M_Basis_swap_apply__dc9b61a54bcb
import Theorems.hex_1e.hex_27.Thm_P2M_Basis_transvectEquiv_apply__a337ed21e963
import Theorems.hex_e8.hex_e4.Thm_P2M_Basis_transvectEquiv_apply__b7ef14f0fd7c
import Theorems.hex_ce.hex_01.Thm_P2M_Basis_transvect__apply__03ca5877df1c
import Theorems.hex_84.hex_75.Thm_P2M_Basis_transvect__apply__1bdd29fda3f2
import Theorems.hex_78.hex_10.Thm_P2M_Basis_transvect_apply__3554c878d91a
import Theorems.hex_c3.hex_09.Thm_P2M_Basis_transvect_apply__c6d95b5429da
import Theorems.hex_80.hex_d3.Thm_P2M_LinearMap_toMatrix__mulVec_bruhat2024_4481c521c4b9
import Theorems.hex_c3.hex_57.Thm_Submodule_comap_subtype_smul
import Theorems.hex_43.hex_30.Thm_Submodule_map_subtype_smul
import Theorems.hex_2a.hex_e6.Thm_Subring_coe_det
import Theorems.hex_83.hex_40.Thm_Subring_coe_map_inv_mul_map
import Theorems.hex_2d.hex_d5.Thm_Subring_coe_map_mul_map_inv
import Theorems.hex_55.hex_75.Thm_Subtype_val_comp_add
import Theorems.hex_4c.hex_d6.Thm_Subtype_val_comp_single
import Theorems.hex_5d.hex_08.Thm_Subtype_val_comp_smul
import Theorems.hex_61.hex_a9.Thm_map_subtype_smul_standard_eq_standard
import Theorems.hex_50.hex_16.Thm_zaddVal_mul
import Theorems.hex_e3.hex_95.Thm_zaddVal_units_map
attribute [local simp] Basis.restrictToLattice_apply
attribute [local simp] Basis.restrict_apply
attribute [local simp] Basis.smulGL_apply
attribute [local simp] Basis.toLinear_symm_ofLinearEquiv_mulVec
attribute [local simp] GL.coe_map_inv_mul_map
attribute [local simp] GL.coe_map_mul_map_inv
attribute [local simp] GL.map_apply
attribute [local simp] GL.map_inv_mul_map
attribute [local simp] GL.map_mul_map_inv
attribute [local simp] GL.map_one
attribute [local simp] LinearMap.GeneralLinearGroup.coe_ofLinearEquiv_bruhat2024
attribute [local simp] Matrix.BlockTriangular.fin_two_iff
attribute [local simp] Matrix.GeneralLinearGroup.mem_upperTriangularSubgroup_iff
attribute [local simp] Matrix.GeneralLinearGroup.toLin_symm_apply
attribute [local simp] P2M_Basis_smul__apply_df6e729461ee
attribute [local simp] P2M_Basis_swap__apply__280e1e1cec15
attribute [local simp] P2M_Basis_swap__apply__cd04b6b0ed1e
attribute [local simp] P2M_Basis_swap__symm_e7ab2aa72738
attribute [local simp] P2M_Basis_swap_apply__293cd211b0be
attribute [local simp] P2M_Basis_swap_apply__dc9b61a54bcb
attribute [local simp] P2M_Basis_transvectEquiv_apply__a337ed21e963
attribute [local simp] P2M_Basis_transvectEquiv_apply__b7ef14f0fd7c
attribute [local simp] P2M_Basis_transvect__apply__03ca5877df1c
attribute [local simp] P2M_Basis_transvect__apply__1bdd29fda3f2
attribute [local simp] P2M_Basis_transvect_apply__3554c878d91a
attribute [local simp] P2M_Basis_transvect_apply__c6d95b5429da
attribute [local simp] P2M_LinearMap_toMatrix__mulVec_bruhat2024_4481c521c4b9
attribute [local simp] Submodule.comap_subtype_smul
attribute [local simp] Submodule.map_subtype_smul
attribute [local simp] Subring.coe_det
attribute [local simp] Subring.coe_map_inv_mul_map
attribute [local simp] Subring.coe_map_mul_map_inv
attribute [local simp] Subtype.val_comp_add
attribute [local simp] Subtype.val_comp_single
attribute [local simp] Subtype.val_comp_smul
attribute [local simp] map_subtype_smul_standard_eq_standard
attribute [local simp] zaddVal_mul
attribute [local simp] zaddVal_units_map


attribute [local simp] Basis.transvectResidue_apply₀
attribute [local simp] Basis.transvectResidue_apply₁

set_option autoImplicit false
suppress_compilation
variable {K : Type*} [Field K]
variable {R : Subring K} [IsDiscreteValuationRing R]
open BruhatTits
set_option synthInstance.maxHeartbeats 30000
open IsLocalRing
set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 500000
namespace BruhatTits
namespace _root_.Basis
theorem _root_.solution [IsFractionRing R K] (b : Basis (Fin 2) K (Fin 2 → K))
    (x : R) (y : b.toSubmodule (R := R)) :
    (b.unipotentResidue x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (⟨b.transvectEquiv x y, b.transvectEquiv_apply_mem x y⟩) := by
  set_option backward.isDefEq.respectTransparency false in
    let b' : Basis (Fin 2) R (b.toSubmodule (R := R)) := b.restrict
    have : y ∈ Submodule.span R (Set.range b') := by
      rw [b'.span_eq]
      trivial
    induction' this using Submodule.span_induction with x hx u v _ _ hu hv a u _ hu
    · obtain ⟨i, rfl⟩ := hx
      have h0 : b 0 = (b.restrict (R := R) 0).val := by
        simp
      have h1 : b 1 = (b.restrict (R := R) 1).val := by
        simp
      dsimp only [b']
      rw [← b.toQuotient'_apply]
      match i with
      | 0 =>
        rw [b.unipotentResidue_apply₀]
        simp only [Fin.isValue, b.toQuotient'_apply, Basis.toLattice_module, Basis.restrict_apply,
          Basis.transvectEquiv_apply₀, b']
        simp_rw [h0]
      | 1 =>
        rw [b.unipotentResidue_apply₁]
        simp only [Fin.isValue, b.toQuotient'_apply, Basis.toLattice_module, Basis.restrict_apply,
          Basis.transvectEquiv_apply₁, b']
        simp_rw [h0, h1]
        rfl
    · simp; rfl
    · simp [hu, hv]
      rfl
    · simp only [Basis.toLattice_module, Submodule.Quotient.mk_smul, SetLike.val_smul]
      erw [LinearMap.CompatibleSMul.map_smul]
      erw [hu]
      simp [Subring.smul_def]
      rfl
end _root_.Basis
end BruhatTits

-- Prove2me | solution 1 for P2M_Basis_swapMatrix_smul_ntwist__30247da3c969
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T10:32:30.102471+00:00
-- url     : https://prove2.me/submissions/1f812212-ee1c-42e2-a5ff-0e5d9f3fb94b

import Definitions.hex_07.hex_e4.Def_BruhatTits_Lattice_Basic
import Definitions.hex_b3.hex_f7.Def_BruhatTits_Utils_ValuationRings
import Definitions.hex_7f.hex_55.Def_BruhatTits_Lattice_Construction
import Theorems.hex_fe.hex_25.Thm_Basis_restrict_apply
import Theorems.hex_c3.hex_a0.Thm_Basis_restrictToLattice_apply
import Theorems.hex_46.hex_fb.Thm_Basis_smulGL_apply
import Theorems.hex_6e.hex_c8.Thm_Basis_smulGL_toSubmodule
import Theorems.hex_90.hex_b3.Thm_P2M_Basis_smul__apply_df6e729461ee
import Theorems.hex_70.hex_86.Thm_Basis_toLinear_symm_ofLinearEquiv_mulVec
import Theorems.hex_f4.hex_c0.Thm_P2M_Basis_swap__apply__280e1e1cec15
import Theorems.hex_57.hex_c8.Thm_P2M_Basis_swap__apply__cd04b6b0ed1e
import Theorems.hex_b8.hex_76.Thm_P2M_Basis_swap__symm_e7ab2aa72738
import Theorems.hex_3d.hex_f8.Thm_P2M_Basis_swap_apply__293cd211b0be
import Theorems.hex_de.hex_20.Thm_P2M_Basis_swap_apply__dc9b61a54bcb
import Theorems.hex_8c.hex_29.Thm_Basis_swap_toSubmodule
import Theorems.hex_9c.hex_e0.Thm_GL_coe_map_inv_mul_map
import Theorems.hex_09.hex_be.Thm_GL_coe_map_mul_map_inv
import Theorems.hex_de.hex_49.Thm_GL_map_apply
import Theorems.hex_ea.hex_a4.Thm_GL_map_inv_mul_map
import Theorems.hex_e3.hex_4b.Thm_GL_map_mul_map_inv
import Theorems.hex_c9.hex_70.Thm_GL_map_one
import Theorems.hex_58.hex_5a.Thm_Matrix_BlockTriangular_fin_two_iff
import Theorems.hex_09.hex_d2.Thm_Matrix_GeneralLinearGroup_mem_upperTriangularSubgroup_iff
import Theorems.hex_2a.hex_e6.Thm_Subring_coe_det
import Theorems.hex_83.hex_40.Thm_Subring_coe_map_inv_mul_map
import Theorems.hex_2d.hex_d5.Thm_Subring_coe_map_mul_map_inv
import Theorems.hex_55.hex_75.Thm_Subtype_val_comp_add
import Theorems.hex_4c.hex_d6.Thm_Subtype_val_comp_single
import Theorems.hex_5d.hex_08.Thm_Subtype_val_comp_smul
import Theorems.hex_50.hex_16.Thm_zaddVal_mul
import Theorems.hex_e3.hex_95.Thm_zaddVal_units_map
attribute [local simp] GL.coe_map_inv_mul_map
attribute [local simp] GL.coe_map_mul_map_inv
attribute [local simp] GL.map_apply
attribute [local simp] GL.map_inv_mul_map
attribute [local simp] GL.map_mul_map_inv
attribute [local simp] GL.map_one
attribute [local simp] Matrix.BlockTriangular.fin_two_iff
attribute [local simp] Matrix.GeneralLinearGroup.mem_upperTriangularSubgroup_iff
attribute [local simp] Subring.coe_det
attribute [local simp] Subring.coe_map_inv_mul_map
attribute [local simp] Subring.coe_map_mul_map_inv
attribute [local simp] Subtype.val_comp_add
attribute [local simp] Subtype.val_comp_single
attribute [local simp] Subtype.val_comp_smul
attribute [local simp] zaddVal_mul
attribute [local simp] zaddVal_units_map


attribute [local simp] Basis.restrict_apply
attribute [local simp] Basis.restrictToLattice_apply
attribute [local simp] Basis.smulGL_apply
attribute [local simp] Basis.smul'_apply
attribute [local simp] Basis.toLinear_symm_ofLinearEquiv_mulVec
attribute [local simp] Basis.swap₂_apply₀
attribute [local simp] Basis.swap₂_apply₁
attribute [local simp] Basis.swap₂_symm
attribute [local simp] Basis.swap_apply₀
attribute [local simp] Basis.swap_apply₁

set_option autoImplicit false
suppress_compilation
variable {K : Type*} [Field K]
variable {R : Subring K}
open BruhatTits
open Basis
variable {ι : Type*}
variable [Fintype ι] [DecidableEq ι]
namespace Basis
theorem _root_.solution (b : Basis (Fin 2) K (Fin 2 → K)) {ϖ : R} (hϖ : Irreducible ϖ)
    (n m : ℕ) :
    b.swapMatrix • (b.ntwist₂ hϖ n m).toSubmodule = (b.ntwist₂ hϖ m n).toSubmodule (R := R) := by
  simp only [swapMatrix]
  rw [← smulGL_toSubmodule]
  conv_rhs => rw [← swap_toSubmodule]
  congr
  ext i : 1
  match i with
  | 0 =>
    simp only [permMatrix, Fin.isValue, smulGL_apply, ntwist₂_apply₀, Subring.smul_def,
      SubmonoidClass.coe_pow, toLinear_symm_ofLinearEquiv_mulVec, map_smul, equiv_apply,
      Equiv.refl_apply, Module.Basis.reindex_apply, swap₂_symm, swap₂_apply₀, swap_apply₀, ntwist₂_apply₁]
  | 1 =>
    simp only [permMatrix, Fin.isValue, smulGL_apply, ntwist₂_apply₁, Subring.smul_def,
      SubmonoidClass.coe_pow, toLinear_symm_ofLinearEquiv_mulVec, map_smul, equiv_apply,
      Equiv.refl_apply, Module.Basis.reindex_apply, swap₂_symm, swap₂_apply₁, swap_apply₁, ntwist₂_apply₀]
end Basis

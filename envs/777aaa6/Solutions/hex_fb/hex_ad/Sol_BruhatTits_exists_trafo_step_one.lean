-- Prove2me | solution 1 for BruhatTits.exists_trafo_step_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T11:18:58.246975+00:00
-- url     : https://prove2.me/submissions/5be88a2e-2361-433d-98bd-e1e892ebd319

import Definitions.hex_77.hex_9b.Def_BruhatTits_Graph_Vertices
import Definitions.hex_5f.hex_a7.Def_BruhatTits_Lattice_Quotient
import Definitions.hex_41.hex_4b.Def_BruhatTits_Utils_GLSubmoduleAction
import Definitions.hex_b4.hex_fa.Def_BruhatTits_Utils_List
import Definitions.hex_47.hex_83.Def_BruhatTits_Graph_Edges
import Theorems.hex_dc.hex_35.Thm_List_smul_lattice_length
import Theorems.hex_c3.hex_a0.Thm_Basis_restrictToLattice_apply
import Theorems.hex_fe.hex_25.Thm_Basis_restrict_apply
import Theorems.hex_46.hex_fb.Thm_Basis_smulGL_apply
import Theorems.hex_70.hex_86.Thm_Basis_toLinear_symm_ofLinearEquiv_mulVec
import Theorems.hex_47.hex_f8.Thm_BruhatTits_Lattice_mapIntermediate_inj_of
import Theorems.hex_6d.hex_90.Thm_BruhatTits_dist_self
import Theorems.hex_ea.hex_84.Thm_BruhatTits_dist_smul_GL_eq_dist
import Theorems.hex_eb.hex_8d.Thm_BruhatTits_inv_mk
import Theorems.hex_d3.hex_9e.Thm_BruhatTits_mapIntermediate_unipotent_smul
import Theorems.hex_a9.hex_eb.Thm_BruhatTits_mulBasisScalar_apply
import Theorems.hex_96.hex_f0.Thm_BruhatTits_scalar_smul_GL_smul
import Theorems.hex_a4.hex_66.Thm_BruhatTits_smul_GL_mono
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
import Theorems.hex_84.hex_a0.Thm_P2M_Basis_ntwist__toSubmodule_le_6698b043c57e
import Theorems.hex_64.hex_0f.Thm_P2M_Basis_ntwist__toSubmodule_le_ntwist__toSubmodule_dea830e69c76
import Theorems.hex_58.hex_f0.Thm_P2M_Basis_ntwist__zero_zero_fe200314a2d0
import Theorems.hex_90.hex_b3.Thm_P2M_Basis_smul__apply_df6e729461ee
import Theorems.hex_08.hex_a6.Thm_P2M_Basis_smul_ntwist__ee7cf44200ea
import Theorems.hex_1d.hex_1f.Thm_P2M_Basis_swapMatrix_smul_ntwist__30247da3c969
import Theorems.hex_f4.hex_c0.Thm_P2M_Basis_swap__apply__280e1e1cec15
import Theorems.hex_57.hex_c8.Thm_P2M_Basis_swap__apply__cd04b6b0ed1e
import Theorems.hex_b8.hex_76.Thm_P2M_Basis_swap__symm_e7ab2aa72738
import Theorems.hex_3d.hex_f8.Thm_P2M_Basis_swap_apply__293cd211b0be
import Theorems.hex_de.hex_20.Thm_P2M_Basis_swap_apply__dc9b61a54bcb
import Theorems.hex_1e.hex_27.Thm_P2M_Basis_transvectEquiv_apply__a337ed21e963
import Theorems.hex_e8.hex_e4.Thm_P2M_Basis_transvectEquiv_apply__b7ef14f0fd7c
import Theorems.hex_f6.hex_64.Thm_P2M_Basis_transvectResidue_apply__556496910c93
import Theorems.hex_2d.hex_40.Thm_P2M_Basis_transvectResidue_apply__d9f90c0bfc03
import Theorems.hex_ce.hex_01.Thm_P2M_Basis_transvect__apply__03ca5877df1c
import Theorems.hex_84.hex_75.Thm_P2M_Basis_transvect__apply__1bdd29fda3f2
import Theorems.hex_78.hex_10.Thm_P2M_Basis_transvect_apply__3554c878d91a
import Theorems.hex_c3.hex_09.Thm_P2M_Basis_transvect_apply__c6d95b5429da
import Theorems.hex_20.hex_a8.Thm_P2M_Basis_unipotentResidue_apply__346093b846ed
import Theorems.hex_49.hex_4d.Thm_P2M_Basis_unipotentResidue_apply__d6e564de5d3b
import Theorems.hex_8c.hex_e2.Thm_P2M_BruhatTits_Lattice_mapIntermediate_eq_span___4df1650ccb1f
import Theorems.hex_86.hex_82.Thm_P2M_BruhatTits_mapIntermediate_stdLine__5e26b89614ae
import Theorems.hex_80.hex_d3.Thm_P2M_LinearMap_toMatrix__mulVec_bruhat2024_4481c521c4b9
import Theorems.hex_c3.hex_57.Thm_Submodule_comap_subtype_smul
import Theorems.hex_43.hex_30.Thm_Submodule_map_subtype_smul
import Theorems.hex_2a.hex_e6.Thm_Subring_coe_det
import Theorems.hex_83.hex_40.Thm_Subring_coe_map_inv_mul_map
import Theorems.hex_2d.hex_d5.Thm_Subring_coe_map_mul_map_inv
import Theorems.hex_55.hex_75.Thm_Subtype_val_comp_add
import Theorems.hex_4c.hex_d6.Thm_Subtype_val_comp_single
import Theorems.hex_5d.hex_08.Thm_Subtype_val_comp_smul
import Theorems.hex_75.hex_29.Thm_cartanDiag_zero
import Theorems.hex_65.hex_fe.Thm_conj_cartanDiag_one_one
import Theorems.hex_a3.hex_5c.Thm_conj_cartanDiag_one_zero
import Theorems.hex_a1.hex_71.Thm_conj_cartanDiag_zero_one
import Theorems.hex_77.hex_2f.Thm_conj_cartanDiag_zero_zero
import Theorems.hex_61.hex_a9.Thm_map_subtype_smul_standard_eq_standard
import Theorems.hex_46.hex_26.Thm_maximalIdeal_smul_eq_uniformizer_smul
import Theorems.hex_4a.hex_77.Thm_unipotent_pow_irred_smul_eq_submodule
import Theorems.hex_50.hex_16.Thm_zaddVal_mul
import Theorems.hex_e3.hex_95.Thm_zaddVal_units_map
attribute [local simp] Basis.restrictToLattice_apply
attribute [local simp] Basis.restrict_apply
attribute [local simp] Basis.smulGL_apply
attribute [local simp] Basis.toLinear_symm_ofLinearEquiv_mulVec
attribute [local simp] BruhatTits.dist_self
attribute [local simp] BruhatTits.dist_smul_GL_eq_dist
attribute [local simp] BruhatTits.inv_mk
attribute [local simp] BruhatTits.mulBasisScalar_apply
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
attribute [local simp] P2M_Basis_transvectResidue_apply__556496910c93
attribute [local simp] P2M_Basis_transvectResidue_apply__d9f90c0bfc03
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
attribute [local simp] cartanDiag_zero
attribute [local simp] conj_cartanDiag_one_one
attribute [local simp] conj_cartanDiag_one_zero
attribute [local simp] conj_cartanDiag_zero_one
attribute [local simp] conj_cartanDiag_zero_zero
attribute [local simp] map_subtype_smul_standard_eq_standard
attribute [local simp] zaddVal_mul
attribute [local simp] zaddVal_units_map


attribute [local simp] List.smul_lattice_length

set_option autoImplicit false
suppress_compilation
variable {K : Type*} [Field K] {R : Subring K}
open BruhatTits
open Pointwise
open IsLocalRing
variable [IsDiscreteValuationRing R] [IsFractionRing R K]
namespace BruhatTits
theorem _root_.solution (M : BruhatTits.Lattice R) (b : Basis (Fin 2) K (Fin 2 → K))
    {ϖ : R} (hϖ : Irreducible ϖ)
    (h1 : M.M < b.toSubmodule)
    (h2 : ϖ • b.toSubmodule < M.M) :
    ∃ (g : GL (Fin 2) K),
        g • M = (b.ntwist₂ hϖ 1 0).toLattice ∧ g • b.toLattice (R := R) = b.toLattice := by
  set_option backward.isDefEq.respectTransparency false in
    let L : BruhatTits.Lattice R := b.toLattice
    let κ := ResidueField R
    let bQ : Basis (Fin 2) κ L.quotient := b.toQuotient'
    let T : BruhatTits.Lattice R := (b.ntwist₂ hϖ 1 0).toLattice
    let T' : Submodule κ L.quotient := L.mapIntermediate T
    have hT' : T' = Submodule.span κ { bQ 1 } :=
      mapIntermediate_stdLine₀ b hϖ
    by_cases h : M.M = (b.ntwist₂ hϖ 0 1).toSubmodule
    · refine ⟨b.swapMatrix, ?_, ?_⟩
      · apply Lattice.ext
        simp [Lattice.smul_M, h, b.swapMatrix_smul_ntwist₂]
      · apply Lattice.ext
        rw [Lattice.smul_M]
        nth_rw 2 [← b.ntwist₂_zero_zero hϖ]
        simp only [Basis.toLattice_module, b.swapMatrix_smul_ntwist₂]
        rw [b.ntwist₂_zero_zero hϖ]
    · obtain ⟨α, hα⟩ := Lattice.mapIntermediate_eq_span'' b M hϖ h1 h2 h
      use b.unipotent (-α)
      have huniL : b.unipotent (-α) • L.M = L.M := by
        simp only [Basis.toLattice_module, L]
        have : -α = ϖ ^ 0 * (-α) := by simp
        nth_rw 2 [← b.ntwist₂_zero_zero hϖ]
        nth_rw 3 [← b.ntwist₂_zero_zero hϖ]
        rw [this]
        apply unipotent_pow_irred_smul_eq_submodule
        simp
      refine ⟨?_, ?_⟩
      · apply L.mapIntermediate_inj_of
        · rw [Lattice.smul_M]
          exact le_trans (smul_GL_mono _ (le_of_lt h1)) (le_of_eq huniL)
        · rw [Lattice.smul_M, ← huniL, maximalIdeal_smul_eq_uniformizer_smul _ hϖ, Subring.smul_def,
            scalar_smul_GL_smul]
          exact smul_GL_mono _ (le_of_lt h2)
        · apply Basis.ntwist₂_toSubmodule_le
        · simp only [maximalIdeal_smul_eq_uniformizer_smul _ hϖ, Basis.toLattice_module, L]
          conv_lhs => rw [← b.ntwist₂_zero_zero hϖ]
          rw [b.smul_ntwist₂]
          apply b.ntwist₂_toSubmodule_le_ntwist₂_toSubmodule
          · simp
          · simp
        · rw [mapIntermediate_unipotent_smul]
          show Submodule.map (b.unipotentResidue (-α)).toLinearMap (b.toLattice.mapIntermediate M) =
            b.toLattice.mapIntermediate T
          rw [hα, LinearMap.map_span, Set.image_singleton, map_add]
          simp only [LinearEquiv.coe_coe, LinearEquiv.coe_toLinearMap]
          rw [Basis.unipotentResidue_apply₁]
          erw [LinearMap.CompatibleSMul.map_smul]
          simpa [Basis.unipotentResidue_apply₀] using hT'.symm
      · apply Lattice.ext
        rwa [Lattice.smul_M]
end BruhatTits

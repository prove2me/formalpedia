-- Prove2me | solution 1 for Matrix.GeneralLinearGroup.toLin_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T09:47:50.61044+00:00
-- url     : https://prove2.me/submissions/d16ae499-2973-44cf-9aed-fe73f886afbf

import Mathlib
import Definitions.hex_4a.hex_c2.Def_BruhatTits_Utils_Subring
import Definitions.hex_e8.hex_37.Def_BruhatTits_Utils_LinearAlgebra
import Theorems.hex_c3.hex_57.Thm_Submodule_comap_subtype_smul
import Theorems.hex_43.hex_30.Thm_Submodule_map_subtype_smul
import Theorems.hex_e9.hex_95.Thm_LinearMap_GeneralLinearGroup_coe_ofLinearEquiv_bruhat2024
import Theorems.hex_80.hex_d3.Thm_P2M_LinearMap_toMatrix__mulVec_bruhat2024_4481c521c4b9
import Theorems.hex_55.hex_75.Thm_Subtype_val_comp_add
import Theorems.hex_4c.hex_d6.Thm_Subtype_val_comp_single
import Theorems.hex_5d.hex_08.Thm_Subtype_val_comp_smul
attribute [local simp] Subtype.val_comp_add
attribute [local simp] Subtype.val_comp_single
attribute [local simp] Subtype.val_comp_smul


attribute [local simp] Submodule.comap_subtype_smul
attribute [local simp] Submodule.map_subtype_smul
attribute [local simp] LinearMap.GeneralLinearGroup.coe_ofLinearEquiv_bruhat2024
attribute [local simp] LinearMap.toMatrix'_mulVec_bruhat2024

set_option autoImplicit false

namespace Matrix.GeneralLinearGroup
theorem _root_.solution {n : Type*} [DecidableEq n]
    [Fintype n] {R : Type*} [CommRing R] (g : LinearMap.GeneralLinearGroup R (n → R))
    (x : n → R) :
    (Matrix.GeneralLinearGroup.toLin.symm g).val.mulVec x = g.val x := by
  simp [Matrix.GeneralLinearGroup.toLin, LinearMap.toMatrixAlgEquiv']
  exact LinearMap.toMatrix'_mulVec_bruhat2024 _ _
end Matrix.GeneralLinearGroup

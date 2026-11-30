-- Prove2me | solution 1 for Submodule.comap_subtype_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T09:43:03.259193+00:00
-- url     : https://prove2.me/submissions/a4484baa-2fd9-4b9e-9dbd-219bc0cb320d

import Mathlib
import Definitions.hex_4a.hex_c2.Def_BruhatTits_Utils_Subring
import Definitions.hex_e8.hex_37.Def_BruhatTits_Utils_LinearAlgebra
import Theorems.hex_55.hex_75.Thm_Subtype_val_comp_add
import Theorems.hex_4c.hex_d6.Thm_Subtype_val_comp_single
import Theorems.hex_5d.hex_08.Thm_Subtype_val_comp_smul
attribute [local simp] Subtype.val_comp_add
attribute [local simp] Subtype.val_comp_single
attribute [local simp] Subtype.val_comp_smul



set_option autoImplicit false
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
namespace Submodule
theorem _root_.solution (I : Ideal R) (p : Submodule R M) :
    Submodule.comap p.subtype (I • p) = I • ⊤ := by
  ext x
  simp [Submodule.mem_smul_top_iff]
end Submodule

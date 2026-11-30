-- Prove2me | solution 1 for Subring.coe_det
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T09:46:49.431253+00:00
-- url     : https://prove2.me/submissions/4f057c28-fdef-412f-be30-ce28e50be893

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Definitions.hex_e0.hex_8c.Def_BruhatTits_Utils_RingHom
import Theorems.hex_de.hex_49.Thm_GL_map_apply
import Theorems.hex_c9.hex_70.Thm_GL_map_one
import Theorems.hex_0b.hex_2f.Thm_GL_map_det
import Theorems.hex_e3.hex_4b.Thm_GL_map_mul_map_inv
import Theorems.hex_ea.hex_a4.Thm_GL_map_inv_mul_map
import Theorems.hex_09.hex_be.Thm_GL_coe_map_mul_map_inv
import Theorems.hex_9c.hex_e0.Thm_GL_coe_map_inv_mul_map
import Theorems.hex_2d.hex_d5.Thm_Subring_coe_map_mul_map_inv
import Theorems.hex_83.hex_40.Thm_Subring_coe_map_inv_mul_map
attribute [local simp] GL.map_apply
attribute [local simp] GL.map_one
attribute [local simp] GL.map_mul_map_inv
attribute [local simp] GL.map_inv_mul_map
attribute [local simp] GL.coe_map_mul_map_inv
attribute [local simp] GL.coe_map_inv_mul_map
attribute [local simp] Subring.coe_map_mul_map_inv
attribute [local simp] Subring.coe_map_inv_mul_map

set_option autoImplicit false
variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
variable {α : Type*} [DecidableEq α] [Fintype α]
variable {K : Type*} [CommRing K] (R : Subring K)
namespace Subring
theorem _root_.solution (g : Matrix α α R) : (g.map Subtype.val).det = g.det := by
  erw [← R.subtype.map_det]
  simp
end Subring

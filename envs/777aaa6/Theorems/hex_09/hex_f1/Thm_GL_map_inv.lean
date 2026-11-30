-- Prove2me | Theorems.hex_09.hex_f1.Thm_GL_map_inv
-- name    : GL.map_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T09:41:22.734753+00:00
-- url     : https://prove2.me/theorems/09f1fc60-6839-4b69-9a40-62af8fb84ee9
-- title:
--   GL: map inv
-- statement:
--   The GL construction uses the map inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/chrisflav/bruhat-tits/blob/1d61dd553feb2d1ed35c249298304b818765779c/BruhatTits/Utils/RingHom.lean#L37-L39
-- source:
--   https://github.com/chrisflav/bruhat-tits/blob/1d61dd553feb2d1ed35c249298304b818765779c/BruhatTits/Utils/RingHom.lean#L37-L39

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Definitions.hex_e0.hex_8c.Def_BruhatTits_Utils_RingHom
set_option autoImplicit false
variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem GL.map_inv (g : GL α R) : GL.map f g⁻¹ = (GL.map f g)⁻¹ := by sorry

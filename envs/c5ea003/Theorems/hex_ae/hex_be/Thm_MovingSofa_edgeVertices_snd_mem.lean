-- Prove2me | Theorems.hex_ae.hex_be.Thm_MovingSofa_edgeVertices_snd_mem
-- name    : MovingSofa.edgeVertices_snd_mem
-- status  : Proved
-- author  : @Tamas Fulop
-- created : 2026-10-05T00:11:45.337986+00:00
-- url     : https://prove2.me/theorems/aebe042f-30a4-45f5-b6dd-05847d368501
-- title:
--   Second edge vertex lies on the exposed edge
-- statement:
--   The second edge vertex of a convex body at an angle lies on the exposed edge at that angle.
-- source:
--   https://github.com/deancureton/MovingSofa/blob/4d5569131940815f47a9ccf3e90a4c5043c56127/MovingSofa/Geometry/Contacts.lean

import Mathlib.Analysis.Convex.Body
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Definitions.hex_d9.hex_f5.Def_MovingSofa_Geometry_Basic
import Definitions.hex_cc.hex_e1.Def_MovingSofa_Geometry_Plane
import Definitions.hex_00.hex_8b.Def_MovingSofa_Geometry_Contacts
noncomputable section

namespace MovingSofa

theorem edgeVertices_snd_mem (K : ConvexBody Point) (t : Real.Angle) :
    (edgeVertices K t).2 ∈ exposedEdge K t := by sorry

end MovingSofa

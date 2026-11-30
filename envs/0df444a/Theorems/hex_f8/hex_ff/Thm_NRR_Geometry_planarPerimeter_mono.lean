-- Prove2me | Theorems.hex_f8.hex_ff.Thm_NRR_Geometry_planarPerimeter_mono
-- name    : NRR.Geometry.planarPerimeter_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:00:26.469732+00:00
-- url     : https://prove2.me/theorems/f8ff1cbd-5062-5e7e-8f8c-8e26b7a750ca
-- title:
--   Geometry: planar Perimeter mono
-- statement:
--   **Monotonicity of the planar perimeter.** A larger convex body has a larger Cauchy
--   perimeter.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterMonotonicity.lean#L35-L45
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterMonotonicity.lean#L35-L45

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
import Definitions.hex_52.hex_0d.Def_NRR_Geometry_ConvexBody_PlanarPerimeterMonotonicity
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory ConvexBody

theorem NRR.Geometry.planarPerimeter_mono
    {K L : ConvexBody Plane}
    (hKL : (K : Set Plane) ⊆ (L : Set Plane)) :
    planarPerimeter K ≤ planarPerimeter L := by sorry

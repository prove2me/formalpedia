-- Prove2me | solution 1 for SphericalGeometry.greatCirclePath_shift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-08-28T03:13:03.650413+00:00
-- url     : https://prove2.me/submissions/13fe620c-f858-4fa4-9dc4-fcfc4f370d1f

import Definitions.hex_81.hex_fb.Def_spherical_great_circle

open SphericalGeometry

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v1 v2 : E) (c s : ℝ) :
    greatCirclePath v1 v2 (s + c)
      = greatCirclePath (Real.cos c • v1 + Real.sin c • v2)
          (-(Real.sin c) • v1 + Real.cos c • v2) s := by
  simp only [greatCirclePath, Real.cos_add, Real.sin_add]
  module

-- Prove2me | Theorems.hex_de.hex_d7.Thm_QEC_Coding_FiberBundle_c0FibersNormalized_normalizeC0Fibers
-- name    : QEC.Coding.FiberBundle.c0FibersNormalized_normalizeC0Fibers
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T05:52:23.111131+00:00
-- url     : https://prove2.me/theorems/ded7eab8-ecef-4551-a788-7e68329359e1
-- title:
--   Fiber Bundle: c0 Fibers Normalized normalize C0 Fibers
-- statement:
--   Explicit fiberwise normalization establishes the normalization invariant.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/CohomologyDistance.lean#L597-L603
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/CohomologyDistance.lean#L597-L603

import Definitions.hex_3c.hex_14.Def_QEC_Coding_FiberBundle_Distance
import Definitions.hex_2d.hex_fd.Def_QEC_Coding_FiberBundle_RandomBase_Expansion
import Definitions.hex_60.hex_1e.Def_QEC_Coding_FiberBundle_RandomTwist
import Definitions.hex_f5.hex_14.Def_QEC_Coding_FiberBundle_CohomologyDistance
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle
universe u

theorem QEC.Coding.FiberBundle.c0FibersNormalized_normalizeC0Fibers
    {baseZero fiberZero : Type u}
    [Fintype fiberZero]
    (u : Word (ZMod 2) (C0Index baseZero fiberZero)) :
    C0FibersNormalized (normalizeC0Fibers u) := by sorry

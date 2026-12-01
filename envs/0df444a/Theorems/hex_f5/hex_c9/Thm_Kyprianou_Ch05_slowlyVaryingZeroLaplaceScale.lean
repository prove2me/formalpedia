-- Prove2me | Theorems.hex_f5.hex_c9.Thm_Kyprianou_Ch05_slowlyVaryingZeroLaplaceScale
-- name    : Kyprianou.Ch05.slowlyVaryingZeroLaplaceScale
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:32:39.275775+00:00
-- url     : https://prove2.me/theorems/f5c9acb1-8805-52a5-8d75-509938614638
-- title:
--   Fixed scales of a normalised Laplace limit at infinity
-- statement:
--   A Laplace normalised limit with a slowly varying factor at zero implies all fixed multiplicative scale limits.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
open Filter Set Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.slowlyVaryingZeroLaplaceScale (f L : Real → Real) (rho : Real) (hL : SlowlyVaryingAtZero L)
    (h : Tendsto (fun t => f t/(t^(-rho)*L (1/t))) atTop (nhds 1))
    (k : Real) (hk : 0 < k) :
    Tendsto (fun t => f (k*t)/(t^(-rho)*L (1/t))) atTop (nhds (k^(-rho))) := by sorry

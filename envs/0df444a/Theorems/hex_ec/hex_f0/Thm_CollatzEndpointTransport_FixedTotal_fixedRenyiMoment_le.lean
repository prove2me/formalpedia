-- Prove2me | Theorems.hex_ec.hex_f0.Thm_CollatzEndpointTransport_FixedTotal_fixedRenyiMoment_le
-- name    : CollatzEndpointTransport.FixedTotal.fixedRenyiMoment_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T08:33:55.419316+00:00
-- url     : https://prove2.me/theorems/ecf05c6c-cd22-4ae7-96e5-be3db27fec4e
-- title:
--   Fixed Total: fixed Renyi Moment le
-- statement:
--   The Fixed Total construction uses the fixed Renyi Moment le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/CollatzEndpointTransport-Palomar/blob/9505e8fd59f2b49a2dad269436766319c57b4012/CollatzEndpointTransport/Linear/CentralRenyiCore.lean#L630-L639
-- source:
--   https://github.com/shaikidris/CollatzEndpointTransport-Palomar/blob/9505e8fd59f2b49a2dad269436766319c57b4012/CollatzEndpointTransport/Linear/CentralRenyiCore.lean#L630-L639

import Definitions.hex_02.hex_e8.Def_CollatzEndpointTransport_Linear_FixedTotalCriticalMoment
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.List.DropRight
import Definitions.hex_9e.hex_ba.Def_CollatzEndpointTransport_Linear_CentralRenyiCore
set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.FixedTotal
open Nat Finset
open scoped Real
noncomputable section
attribute [local instance] CollatzEndpointTransport.FixedTotal.centralMomentCompositionDecidableEq

theorem CollatzEndpointTransport.FixedTotal.fixedRenyiMoment_le
    (N s : ℕ) {theta : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta ≤ 1) :
    fixedRenyiMoment N s theta ≤
      4 * fixedLiftMoment N s theta /
        ((fixedSet N s).card : ℝ) ^ (1 + theta) := by sorry

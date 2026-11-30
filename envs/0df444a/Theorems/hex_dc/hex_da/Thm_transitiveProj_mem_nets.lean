-- Prove2me | Theorems.hex_dc.hex_da.Thm_transitiveProj_mem_nets
-- name    : transitiveProj_mem_nets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:52:03.826742+00:00
-- url     : https://prove2.me/theorems/dcda753b-6400-56a0-b3de-55b27a849e33
-- title:
--   transitive Proj mem nets: transitive Proj mem nets
-- statement:
--   Transitive projection lands in the appropriate net when k < K.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L286-L291
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L286-L291

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]

theorem transitiveProj_mem_nets {s : Set A} {D : ℝ} (dn : DyadicNets s D)
    (hnet_nonempty : ∀ k, (dn.nets k).Nonempty)
    (K k : ℕ) (hk : k < K) (u : A) :
    transitiveProj dn hnet_nonempty K k u ∈ dn.nets k := by sorry

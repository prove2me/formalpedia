-- Prove2me | Theorems.hex_e8.hex_80.Thm_GlobalTheory_FourierInv_delta_one
-- name    : GlobalTheory.FourierInv.delta_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:34:46.106657+00:00
-- url     : https://prove2.me/theorems/e880c289-b4d3-53c8-9e02-c5bc2967213c
-- title:
--   Fourier Inv: delta one
-- statement:
--   The Fourier Inv construction uses the delta one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralElementCartierDualTrace.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralElementCartierDualTrace.lean#L33-L38

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_06.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteHopfPointsSeparate
import Definitions.hex_85.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralElementCartierDualTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FourierInv

theorem GlobalTheory.FourierInv.delta_one {K : Type} [Field K] {H : Type} [CommRing H] [HopfAlgebra K H]
    [FiniteDimensional K H] :
    (toConv (1 : WithConv (H →ₐ[K] K)).ofConv.toLinearMap : CartierDual K H) = 1 := by sorry

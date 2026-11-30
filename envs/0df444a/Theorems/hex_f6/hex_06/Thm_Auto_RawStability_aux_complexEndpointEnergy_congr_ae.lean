-- Prove2me | Theorems.hex_f6.hex_06.Thm_Auto_RawStability_aux_complexEndpointEnergy_congr_ae
-- name    : Auto.RawStability.aux_complexEndpointEnergy_congr_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:39:14.890135+00:00
-- url     : https://prove2.me/theorems/f6064c5b-9d3f-5a73-b4ec-de33bf32c256
-- title:
--   Raw Stability: aux complex Endpoint Energy congr ae
-- statement:
--   The literal complex endpoint energy is insensitive to almost-everywhere changes
--   of any of its input components.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4024-L4044
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4024-L4044

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
open Auto.RawStability

theorem Auto.RawStability.aux_complexEndpointEnergy_congr_ae
    {n J : ℕ} (t : Fin (J + 1) → ℝ) (htpos : ∀ k, 0 < t k)
    (f g : Fin n → rteRealVector n → ℂ)
    (hfg : ∀ i, f i =ᵐ[volume] g i) :
    complexEndpointEnergy J t unitIntervalKernel f =
      complexEndpointEnergy J t unitIntervalKernel g := by sorry

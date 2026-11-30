-- Prove2me | Theorems.hex_ee.hex_17.Thm_Auto_RawStability_aux_packDifferenceCMLM_coeFn_ae_of_forall
-- name    : Auto.RawStability.aux_packDifferenceCMLM_coeFn_ae_of_forall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:25:03.469973+00:00
-- url     : https://prove2.me/theorems/ee17f16f-2c51-4438-9ce6-ba1d5c8581de
-- title:
--   Raw Stability: aux pack Difference CMLM coe Fn ae of forall
-- statement:
--   The packed differences have the corresponding coordinatewise raw
--   representative on the counting-product space.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L3836-L3854
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L3836-L3854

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

theorem Auto.RawStability.aux_packDifferenceCMLM_coeFn_ae_of_forall
    {J : ℕ} {ι Y : Type*} {X : ι → Type*} [Fintype ι]
    [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    [∀ i, SeminormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (B : Fin (J + 1) → ContinuousMultilinearMap ℂ X (Lp ℂ 2 μ)) (x : ∀ i, X i)
    (raw : Fin (J + 1) → Y → ℂ) (hraw : ∀ j, (B j x : Y → ℂ) =ᵐ[μ] raw j) :
    ((aux_packDifferenceCMLM B x : Lp ℂ 2 ((Measure.count : Measure (Fin J)).prod μ)) :
      Fin J × Y → ℂ) =ᵐ[(Measure.count : Measure (Fin J)).prod μ]
      fun z ↦ raw z.1.succ z.2 - raw z.1.castSucc z.2 := by sorry

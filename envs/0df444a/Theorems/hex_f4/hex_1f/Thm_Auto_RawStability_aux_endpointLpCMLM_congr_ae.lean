-- Prove2me | Theorems.hex_f4.hex_1f.Thm_Auto_RawStability_aux_endpointLpCMLM_congr_ae
-- name    : Auto.RawStability.aux_endpointLpCMLM_congr_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:24:52.271128+00:00
-- url     : https://prove2.me/theorems/f41f6570-9dfa-4170-926d-2be420e975a3
-- title:
--   Raw Stability: aux endpoint Lp CMLM congr ae
-- statement:
--   Endpoint packagings at two admissible exponent tuples agree almost
--   everywhere when their input representatives agree coordinatewise.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L3971-L4018
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L3971-L4018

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

theorem Auto.RawStability.aux_endpointLpCMLM_congr_ae
    {n J : ℕ} (p q : Fin n → ENNReal)
    [∀ i, Fact (1 ≤ p i)] [∀ i, Fact (1 ≤ q i)]
    (hp_top : ∀ i, p i ≠ ∞) (hq_top : ∀ i, q i ≠ ∞)
    (hpsum : ∑ i, (p i)⁻¹ = (2 : ENNReal)⁻¹)
    (hqsum : ∑ i, (q i)⁻¹ = (2 : ENNReal)⁻¹)
    (t : Fin (J + 1) → ℝ) (htpos : ∀ k, 0 < t k)
    (f : ∀ i, Lp ℂ (p i) (volume : Measure (rteRealVector n)))
    (g : ∀ i, Lp ℂ (q i) (volume : Measure (rteRealVector n)))
    (hfg : ∀ i, (f i : rteRealVector n → ℂ) =ᵐ[volume] (g i : rteRealVector n → ℂ)) :
    ((aux_endpointLpCMLM p hp_top hpsum t htpos f :
      Lp ℂ 2 ((Measure.count : Measure (Fin J)).prod
        (volume : Measure (rteRealVector n)))) : Fin J × rteRealVector n → ℂ) =ᵐ[
        (Measure.count : Measure (Fin J)).prod (volume : Measure (rteRealVector n))]
      ((aux_endpointLpCMLM q hq_top hqsum t htpos g :
        Lp ℂ 2 ((Measure.count : Measure (Fin J)).prod
          (volume : Measure (rteRealVector n)))) : Fin J × rteRealVector n → ℂ) := by sorry

-- Prove2me | Theorems.hex_e6.hex_79.Thm_GlobalTheory_CuspGeneric_WhitEq_avg_eq_setIntegral
-- name    : GlobalTheory.CuspGeneric.WhitEq.avg_eq_setIntegral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:38:00.98918+00:00
-- url     : https://prove2.me/theorems/e6795731-5c92-5c4a-8489-592ba57bd292
-- title:
--   Whit Eq: avg eq set Integral
-- statement:
--   The Whit Eq construction uses the avg eq set Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IteratedColumnTransformEqGlobalWhittaker.lean#L13-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IteratedColumnTransformEqGlobalWhittaker.lean#L13-L47

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_4a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IteratedColumnTransformEqGlobalWhittaker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep
noncomputable section
open MeasureTheory GroundTheory.Automorphic.FourierWhittaker
open GlobalTheory GlobalTheory.CuspGeneric GlobalTheory.CuspGeneric.WhitEq

theorem GlobalTheory.CuspGeneric.WhitEq.avg_eq_setIntegral {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [m : MeasurableSpace G] [hB : BorelSpace G]
    (Γ : AddSubgroup G) [Countable Γ] (μ : Measure G) [μ.IsAddHaarMeasure] (D : Set G)
    (hD : IsAddFundamentalDomain Γ D μ) (h1 : μ D = 1) (Φ : G → ℂ)
    (hΦ : ∀ γ ∈ Γ, ∀ x, Φ (γ + x) = Φ x) :
    avg Γ Φ = ∫ x in D, Φ x ∂μ := by sorry

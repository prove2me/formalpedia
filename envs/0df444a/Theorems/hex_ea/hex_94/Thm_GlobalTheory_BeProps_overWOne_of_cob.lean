-- Prove2me | Theorems.hex_ea.hex_94.Thm_GlobalTheory_BeProps_overWOne_of_cob
-- name    : GlobalTheory.BeProps.overWOne_of_cob
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:30:25.912976+00:00
-- url     : https://prove2.me/theorems/ea948dac-275a-544f-91b2-f2488c0ec5b4
-- title:
--   Be Props: over WOne of cob
-- statement:
--   The Be Props construction uses the over WOne of cob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConstantCoeffJetLogG.lean#L192-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConstantCoeffJetLogG.lean#L192-L216

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
import Definitions.hex_e7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConstantCoeffJetLogG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
noncomputable section
open GlobalTheory GlobalTheory.BeProps
open MvPowerSeries GlobalTheory.ThStr Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric
variable {l : ℕ} [hl : Fact l.Prime] {d : ℕ}
variable [NeZero d]

theorem GlobalTheory.BeProps.overWOne_of_cob {be : MvPowerSeries (ZMod d) ℂ_[l]} (hbe : constantCoeff be = 0)
    {a₁ a₂ a₃ : ZMod d → MvPowerSeries (ZMod d × Fin 2) ℂ_[l]} {b₁ b₂ b₃ : ZMod d → MvPowerSeries (Bool × ZMod d) ℂ_[l]}
    (ha₁ : ∀ s, constantCoeff (a₁ s) = 0) (ha₂ : ∀ s, constantCoeff (a₂ s) = 0) (ha₃ : ∀ s, constantCoeff (a₃ s) = 0)
    (hb₁ : ∀ s, constantCoeff (b₁ s) = 0) (hb₂ : ∀ s, constantCoeff (b₂ s) = 0) (hb₃ : ∀ s, constantCoeff (b₃ s) = 0)
    (h₁ : ∀ s, subst (jetLogG l d (β := Fin 2)) (a₁ s) = rename (sideEmb d) (b₁ s))
    (h₂ : ∀ s, subst (jetLogG l d (β := Fin 2)) (a₂ s) = rename (sideEmb d) (b₂ s))
    (h₃ : ∀ s, subst (jetLogG l d (β := Fin 2)) (a₃ s) = rename (sideEmb d) (b₃ s))
    (hF : IntegralW (expMv (subst b₁ be - subst b₂ be - subst b₃ be))) :
    product_zeroth_first_parts.OverWOne l (subst (jetLogG l d (β := Fin 2)) (product_zeroth_first_parts.expS ℂ_[l] (subst a₁ be - subst a₂ be - subst a₃ be))) := by sorry

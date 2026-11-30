-- Prove2me | Theorems.hex_fe.hex_ec.Thm_GlobalTheory_BeProps_subst_jet_subst
-- name    : GlobalTheory.BeProps.subst_jet_subst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:40:41.166111+00:00
-- url     : https://prove2.me/theorems/feecc016-7130-5ea7-acb4-d8f64ea69dce
-- title:
--   Be Props: subst jet subst
-- statement:
--   The Be Props construction uses the subst jet subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConstantCoeffJetLogG.lean#L178-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConstantCoeffJetLogG.lean#L178-L186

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

theorem GlobalTheory.BeProps.subst_jet_subst (be : MvPowerSeries (ZMod d) ℂ_[l]) {a : ZMod d → MvPowerSeries (ZMod d × Fin 2) ℂ_[l]}
    {b : ZMod d → MvPowerSeries (Bool × ZMod d) ℂ_[l]} (ha : ∀ s, constantCoeff (a s) = 0)
    (hb : ∀ s, constantCoeff (b s) = 0) (h : ∀ s, subst (jetLogG l d (β := Fin 2)) (a s) = rename (sideEmb d) (b s)) :
    subst (jetLogG l d (β := Fin 2)) (subst a be) = rename (sideEmb d) (subst b be) := by sorry

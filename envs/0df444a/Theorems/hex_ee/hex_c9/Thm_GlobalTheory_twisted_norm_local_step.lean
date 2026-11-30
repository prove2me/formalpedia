-- Prove2me | Theorems.hex_ee.hex_c9.Thm_GlobalTheory_twisted_norm_local_step
-- name    : GlobalTheory.twisted_norm_local_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:32:02.802298+00:00
-- url     : https://prove2.me/theorems/eec9c4b4-51fa-5505-80ba-ad654a22d4b4
-- title:
--   Global Theory: twisted norm local step
-- statement:
--   The Global Theory construction uses the twisted norm local step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedNormUnitCommutation.lean#L10-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedNormUnitCommutation.lean#L10-L86

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordL
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntCZero
import Definitions.hex_c0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormUnitCommutation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.AwayOrb GlobalTheory.FinClsLoc
open scoped TensorProduct Classical
open GlobalTheory

theorem GlobalTheory.twisted_norm_local_step : ∀ {A K : Type} [Ring A] [CommRing K] [Algebra K A] (σ : A →+* Aᵐᵒᵖ), (∀ x, (σ (σ x).unop).unop = x) →
    ∀ (β Y k z m : Aˣ) (a : A) (lam s : Kˣ), (σ (β : A)).unop = β →
    (Y : A) * β * (σ (Y : A)).unop = algebraMap K A s * β → Commute a Y →
    (k : A) * (a * β) * (σ (k : A)).unop = algebraMap K A lam → k⁻¹ = z * m → Commute (z : A) Y →
    (∀ m' : Aˣ, (m' : A) = m * (σ (m : A)).unop * ((β⁻¹ : Aˣ) : A) → Commute (m' : A) Y →
      (β : A) * (σ (m' : A)).unop * ((β⁻¹ : Aˣ) : A) = m' →
      ∃ v : Aˣ, Commute (v : A) Y ∧ (m' : A) = v * ((β : A) * (σ (v : A)).unop * ((β⁻¹ : Aˣ) : A))) →
    ∃ z' : Aˣ, Commute (z' : A) Y ∧ a = algebraMap K A lam * ((z' : A) * β * (σ (z' : A)).unop * ((β⁻¹ : Aˣ) : A)) := by sorry

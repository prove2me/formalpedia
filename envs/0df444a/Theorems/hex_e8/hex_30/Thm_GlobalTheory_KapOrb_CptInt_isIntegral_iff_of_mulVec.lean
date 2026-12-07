-- Prove2me | Theorems.hex_e8.hex_30.Thm_GlobalTheory_KapOrb_CptInt_isIntegral_iff_of_mulVec
-- name    : GlobalTheory.KapOrb.CptInt.isIntegral_iff_of_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:41:32.75763+00:00
-- url     : https://prove2.me/theorems/e830d208-c6be-5c5d-b754-a6e2eccbd879
-- title:
--   Cpt Int: is Integral iff of mul Vec
-- statement:
--   The Cpt Int construction uses the is Integral iff of mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemCompactPartCentralizerIffTorusIntegralUnits.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemCompactPartCentralizerIffTorusIntegralUnits.lean#L16-L27

import Mathlib
import Definitions.hex_40.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusOfSpec
import Definitions.hex_ec.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSummandGoodPlaceIndicator
import Definitions.hex_80.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCommutingEqMulNormOneTorus
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactClosureZpowersIffBoundedEntriesStatement
import Definitions.hex_ed.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralMatrixIffBoundedPowers
import Definitions.hex_41.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompactPartCentralizerIffTorusIntegralUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat GlobalTheory.KapOrb
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.KapOrb GlobalTheory.KapOrb.CptInt
open GlobalTheory.UnitLemma

theorem GlobalTheory.KapOrb.CptInt.isIntegral_iff_of_mulVec {K : UQ} (B : InvAlg K) {n : ℕ} (φ : B.A ≃ₗ[K.E] (Fin n → K.E)) (a : B.A)
    (M : Matrix (Fin n) (Fin n) K.E) (h : ∀ y, φ (a * y) = M *ᵥ φ y) : IsIntegral K.O a ↔ IsIntegral K.O M := by sorry

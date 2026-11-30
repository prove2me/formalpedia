-- Prove2me | Theorems.hex_ec.hex_6c.Thm_GlobalTheory_PerpModulus_pairMap_apply
-- name    : GlobalTheory.PerpModulus.pairMap_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:43:06.65911+00:00
-- url     : https://prove2.me/theorems/ec6c9cf9-6eff-4532-923a-906a1a6b0e40
-- title:
--   Perp Modulus: pair Map apply
-- statement:
--   The Perp Modulus construction uses the pair Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SignedFormOrthogonalFinrankDetUnitary.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SignedFormOrthogonalFinrankDetUnitary.lean#L24-L28

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_a3.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SignedFormOrthogonalFinrankDetUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.PerpModulus
open GlobalTheory.FlagLeviGroup
open scoped ComplexOrder
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.PerpModulus.pairMap_apply (V : Submodule ℂ (Fin n → ℂ)) (y : Fin n → ℂ) (i) :
    pairMap ε V y i = star (Module.finBasis ℂ V i : Fin n → ℂ) ⬝ᵥ (Formalism.REAL.Jm ε *ᵥ y) := by sorry

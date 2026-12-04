-- Prove2me | Theorems.hex_fd.hex_6b.Thm_GlobalTheory_HeisCoord_cancel_gen
-- name    : GlobalTheory.HeisCoord.cancel_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:14:41.348722+00:00
-- url     : https://prove2.me/theorems/fd6b90bd-6b52-5af1-b00f-04786f64f05b
-- title:
--   Heis Coord: cancel gen
-- statement:
--   The Heis Coord construction uses the cancel gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThetaUnipotentConjugation.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThetaUnipotentConjugation.lean#L23-L30

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_99.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeisCoord
open GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices (gramA gramInvA)
open Matrix
variable {D : D7}

theorem GlobalTheory.HeisCoord.cancel_gen {R : Type} [CommRing R] (σ : R →+* R) {n : ℕ} {H H' J J' : Matrix (Fin n) (Fin n) R}
    (hH : H * H' = 1) (hJ : J' * J = 1) {v w : Fin n → R}
    (h : Formalism.UG.cT σ H *ᵥ (J *ᵥ v) = Formalism.UG.cT σ H *ᵥ (J *ᵥ w)) : v = w := by sorry

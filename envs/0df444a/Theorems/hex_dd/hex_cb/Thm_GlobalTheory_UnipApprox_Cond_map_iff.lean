-- Prove2me | Theorems.hex_dd.hex_cb.Thm_GlobalTheory_UnipApprox_Cond_map_iff
-- name    : GlobalTheory.UnipApprox.Cond.map_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:45:00.929294+00:00
-- url     : https://prove2.me/theorems/ddcbba26-f0e9-5ce5-96de-8d68c61e2862
-- title:
--   Cond: map iff
-- statement:
--   The Cond construction uses the map iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrongApproximationUnitaryUnipotentRadical.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrongApproximationUnitaryUnipotentRadical.lean#L54-L59

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix NumberField Topology Filter
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UnipApprox
open GlobalTheory.TwoStepUnipotent
variable {S : Type} [Ring S]

theorem GlobalTheory.UnipApprox.Cond.map_iff {R : Type} [Ring R] {st : S →+ S} {st₀ : R →+ R} (f : R →+* S)
    (hf : Function.Injective f) (hst : ∀ x, f (st₀ x) = st (f x)) {e g : R} :
    Cond st (f e) (f g) ↔ Cond st₀ e g := by sorry

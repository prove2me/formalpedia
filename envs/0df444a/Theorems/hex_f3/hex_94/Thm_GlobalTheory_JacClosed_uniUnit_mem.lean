-- Prove2me | Theorems.hex_f3.hex_94.Thm_GlobalTheory_JacClosed_uniUnit_mem
-- name    : GlobalTheory.JacClosed.uniUnit_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T20:50:52.076047+00:00
-- url     : https://prove2.me/theorems/f394dcdf-17f0-5ac7-9d9e-66a60258f783
-- title:
--   Jac Closed: uni Unit mem
-- statement:
--   The Jac Closed construction uses the uni Unit mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/T2SpaceCmHostAdeles.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/T2SpaceCmHostAdeles.lean#L70-L71

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_e8.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_T2SpaceCmHostAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.JacClosed
open GlobalTheory.MixModel.HypDec
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ}

theorem GlobalTheory.JacClosed.uniUnit_mem (U : Mx D ρ ρ) (h0 : ∀ i j : Fin ρ, j < i → U i j = 0) (h1 : ∀ i, U i i = 1) :
    uniUnit U h0 h1 ∈ upperUni ρ (AE D) := by sorry

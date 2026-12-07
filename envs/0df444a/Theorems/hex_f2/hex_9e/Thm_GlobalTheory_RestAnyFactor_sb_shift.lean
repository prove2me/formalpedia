-- Prove2me | Theorems.hex_f2.hex_9e.Thm_GlobalTheory_RestAnyFactor_sb_shift
-- name    : GlobalTheory.RestAnyFactor.sb_shift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:59:35.733165+00:00
-- url     : https://prove2.me/theorems/f29e8bdf-549b-575c-a9ff-d2f3a089d200
-- title:
--   Rest Any Factor: sb shift
-- statement:
--   The Rest Any Factor construction uses the sb shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousSingleV.lean#L62-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousSingleV.lean#L62-L94

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSingleV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped RestrictedProduct
noncomputable section
open GlobalTheory GlobalTheory.RestAnyFactor
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.RestAnyFactor.sb_shift (v : Pl F) {κ : Type} [Fintype κ] (y₀ : κ → Fv F v) (c : ℂ) {ψ : (κ → Fv F v) → ℂ}
    {g : (κ → Af F) → ℂ} (hψ : ψ ∈ SB (κ → Fv F v)) (hg : g ∈ SB (κ → Af F)) :
    (fun y : κ → Af F => c * ψ (fun i => evalV F v (y i)) *
      g (fun i => y i + singleV F v (y₀ i - evalV F v (y i)))) ∈ SB (κ → Af F) := by sorry

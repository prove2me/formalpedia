-- Prove2me | Theorems.hex_eb.hex_9b.Thm_GlobalTheory_WeylFour_eInf_continuous
-- name    : GlobalTheory.WeylFour.eInf_continuous
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:13:36.374412+00:00
-- url     : https://prove2.me/theorems/eb9bc44c-4a77-503a-b5bd-6f41c29cbb3b
-- title:
--   Weyl Four: e Inf continuous
-- statement:
--   The Weyl Four construction uses the e Inf continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFourierTransformSurjectiveIntegral.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFourierTransformSurjectiveIntegral.lean#L26-L33

import Mathlib
import Definitions.hex_72.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualFor
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanSchwartzTraceFourierBijective
import Definitions.hex_1a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFourierTransformSurjectiveIntegral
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeylFour
open scoped GlobalTheory.VacAny
open GlobalTheory GlobalTheory.WeylFour

theorem GlobalTheory.WeylFour.eInf_continuous {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
    (y : κ → mixedEmbedding.mixedSpace F) : Continuous (fun x => eInf x y) := by sorry

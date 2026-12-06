-- Prove2me | Theorems.hex_ff.hex_6e.Thm_GlobalTheory_ThK_PlaneEv_Clo_ei_E
-- name    : GlobalTheory.ThK.PlaneEv.Clo.ei_E
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:31:22.477182+00:00
-- url     : https://prove2.me/theorems/ff6eebe0-69bc-51e0-8736-b5eedf462722
-- title:
--   Clo: ei E
-- statement:
--   The Clo construction uses the ei E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneEvaluationClosureDerivatives.lean#L211-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneEvaluationClosureDerivatives.lean#L211-L222

import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneEvaluationClosureDerivatives
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneEv GlobalTheory.ThK.PlaneEv.Clo
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable {n d d₁ : ℕ} (hd : d = d₁ + 2)
variable (hD : HasDH F (Fin n × Fin d))

theorem GlobalTheory.ThK.PlaneEv.Clo.ei_E (a₁ b₁ : Fin n × Fin d₁ → mixedEmbedding.mixedSpace F) (g : SInf F (Fin n × Fin d)) :
    ⇑(ei F hd (Dop hD (ins0 hd a₁) (ins0 hd b₁) g)) = dH a₁ b₁ ⇑(ei F hd g) := by sorry

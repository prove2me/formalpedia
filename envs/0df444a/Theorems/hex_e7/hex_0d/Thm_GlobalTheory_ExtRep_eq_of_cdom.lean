-- Prove2me | Theorems.hex_e7.hex_0d.Thm_GlobalTheory_ExtRep_eq_of_cdom
-- name    : GlobalTheory.ExtRep.eq_of_cdom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:56:00.463228+00:00
-- url     : https://prove2.me/theorems/e70d83e0-8a8c-5e6f-9220-fb61f7eaede7
-- title:
--   Ext Rep: eq of cdom
-- statement:
--   The Ext Rep construction uses the eq of cdom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsExtremalUnitVectorSameHighestImage.lean#L81-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsExtremalUnitVectorSameHighestImage.lean#L81-L117

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_de.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExtremalNegativeSets
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemUJsetOfKset
import Definitions.hex_e0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsKStableOfMemLowKSub
import Definitions.hex_1a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtremalUnitVectorSameHighestImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.IndefR.FWT Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ExtRep
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.ExtRep.eq_of_cdom {ν Λ m : Fin n → ℝ} (h : CDom ε ν Λ)
    (hm : ∀ a b, a < b → ε a = ε b → m b < m a) (hle : ∑ a, Λ a * m a ≤ ∑ a, ν a * m a) : ν = Λ := by sorry

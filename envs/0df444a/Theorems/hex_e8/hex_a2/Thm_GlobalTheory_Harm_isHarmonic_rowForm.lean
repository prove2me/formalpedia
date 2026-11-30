-- Prove2me | Theorems.hex_e8.hex_a2.Thm_GlobalTheory_Harm_isHarmonic_rowForm
-- name    : GlobalTheory.Harm.isHarmonic_rowForm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:58:15.58795+00:00
-- url     : https://prove2.me/theorems/e8a2909f-a91f-4f18-8b53-32a20de4117c
-- title:
--   Harm: is Harmonic row Form
-- statement:
--   The Harm construction uses the is Harmonic row Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L92-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L92-L97

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype κ]

theorem GlobalTheory.Harm.isHarmonic_rowForm (t : T) (r : Fin p ⊕ Fin q) (v : κ → R) :
    IsHarmonic (rowForm t r v : Poly R T p q κ) := by sorry

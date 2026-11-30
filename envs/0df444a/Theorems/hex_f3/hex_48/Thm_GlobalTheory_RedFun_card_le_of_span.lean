-- Prove2me | Theorems.hex_f3.hex_48.Thm_GlobalTheory_RedFun_card_le_of_span
-- name    : GlobalTheory.RedFun.card_le_of_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:03:37.367094+00:00
-- url     : https://prove2.me/theorems/f348ca96-5ba3-5cbf-986b-dd3f2690d938
-- title:
--   Red Fun: card le of span
-- statement:
--   The Red Fun construction uses the card le of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardLeOfSpan.lean#L14-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardLeOfSpan.lean#L14-L42

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RedFun
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions TensorProduct
open scoped LaurentSeries PowerSeries

theorem GlobalTheory.RedFun.card_le_of_span {k R N : Type} [Field k] [CommRing R] [Algebra k R] [AddCommGroup N] [Module k N]
    {ε : R} (hε : IsIdempotentElem ε) (h0 : ε ≠ 0) {s t : ℕ} (u : Fin s → R ⊗[k] N) (b : Fin t → N)
    (hb : LinearIndependent k b) (h : ∀ j, ε ⊗ₜ[k] b j ∈ Submodule.span R (Set.range u)) : t ≤ s := by sorry

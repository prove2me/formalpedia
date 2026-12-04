-- Prove2me | Theorems.hex_f0.hex_86.Thm_GlobalTheory_IoInj_series_form
-- name    : GlobalTheory.IoInj.series_form
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:54:16.059466+00:00
-- url     : https://prove2.me/theorems/f086d9e7-4008-568f-b71e-ecaa90fc63c6
-- title:
--   Io Inj: series form
-- statement:
--   The Io Inj construction uses the series form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionInjectiveSaturatedInter.lean#L11-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionInjectiveSaturatedInter.lean#L11-L36

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IoInj
open PowerSeries

theorem GlobalTheory.IoInj.series_form {O : Type} [CommRing O] (ϖ : O) (hO : ∀ a, IsUnit a ∨ ϖ ∣ a) (a : O⟦X⟧) :
    (∃ b, a = C ϖ * b) ∨ ∃ (b : O⟦X⟧) (k : ℕ) (u : O⟦X⟧), IsUnit u ∧ a = C ϖ * b + X ^ k * u := by sorry

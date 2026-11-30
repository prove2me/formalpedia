-- Prove2me | Theorems.hex_ff.hex_0d.Thm_GlobalTheory_LiftPole_isZetaCont_of_entire
-- name    : GlobalTheory.LiftPole.isZetaCont_of_entire
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:10:52.504457+00:00
-- url     : https://prove2.me/theorems/ff0ddd9f-855b-5416-ba7d-846a0087cde0
-- title:
--   Lift Pole: is Zeta Cont of entire
-- statement:
--   The Lift Pole construction uses the is Zeta Cont of entire property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EventuallyEqOfIsZetaCont.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EventuallyEqOfIsZetaCont.lean#L34-L44

import Mathlib
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SimplePoleTwistedLift
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_b4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyEqOfIsZetaCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LiftPole
open scoped Topology
open NumberField IsDedekindDomain Filter GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.SimplePoleTwistedLift
variable {K : Type} [Field K] [NumberField K] {T : Set (HeightOneSpectrum (𝓞 K))}

theorem GlobalTheory.LiftPole.isZetaCont_of_entire {Y : ℂ → ℂ} (hY : Differentiable ℂ Y)
    (h : ∀ s : ℂ, 1 < s.re → Y s = (s - 1) * zetaOff T s) : IsZetaCont T fun s => (s - 1)⁻¹ * Y s := by sorry

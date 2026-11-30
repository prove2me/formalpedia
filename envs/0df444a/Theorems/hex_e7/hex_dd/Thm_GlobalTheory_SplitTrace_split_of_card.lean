-- Prove2me | Theorems.hex_e7.hex_dd.Thm_GlobalTheory_SplitTrace_split_of_card
-- name    : GlobalTheory.SplitTrace.split_of_card
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:35:46.729372+00:00
-- url     : https://prove2.me/theorems/e7ddd086-52d4-4e45-b03f-ed342b196576
-- title:
--   Split Trace: split of card
-- statement:
--   The Split Trace construction uses the split of card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntTraceModEqSumResiduesSplitPrime.lean#L16-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntTraceModEqSumResiduesSplitPrime.lean#L16-L61

import Mathlib
import Definitions.hex_d0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntTraceModEqSumResiduesSplitPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.SplitTrace
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.SplitTrace.split_of_card (p : ℕ) (hp : p.Prime) {ι : Type} [Fintype ι] (e : ι → HeightOneSpectrum (𝓞 K))
    (he : Function.Injective e) (hmem : ∀ i, (p : 𝓞 K) ∈ (e i).asIdeal)
    (hcard : Fintype.card ι = Module.finrank ℚ K) :
    (∀ i, Ideal.absNorm (e i).asIdeal = p) ∧ Ideal.span {(p : 𝓞 K)} = ⨅ i, (e i).asIdeal := by sorry

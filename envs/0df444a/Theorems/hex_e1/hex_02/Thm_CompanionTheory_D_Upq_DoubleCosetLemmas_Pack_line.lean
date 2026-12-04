-- Prove2me | Theorems.hex_e1.hex_02.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Pack_line
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.Pack.line
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:10:26.011543+00:00
-- url     : https://prove2.me/theorems/e102cb15-5360-58bd-b63b-43b644193edd
-- title:
--   Pack: line
-- statement:
--   The Pack construction uses the line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/LocBox.lean#L29-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/LocBox.lean#L29-L54

import Definitions.hex_e9.hex_e6.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocMeas
import Definitions.hex_c7.hex_1b.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocBox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val MeasureTheory
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl instMeasMat)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
variable [MeasurableSpace (Cv v)] [BorelSpace (Cv v)] {μ : Measure (Cv v)}

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.Pack.line (h : Pack μ) {ι : Type} [Fintype ι] (y : ι → Cv v)
    (hy : ∀ j, y j ≠ 0 → ∀ j', j' ≠ j → y j' = 0) :
    μ {x | Valued.v x ≤ 1 ∧ ∀ j, Valued.v (x * y j) ≤ 1} = ∏ j, ENNReal.ofReal (gR (y j)) := by sorry

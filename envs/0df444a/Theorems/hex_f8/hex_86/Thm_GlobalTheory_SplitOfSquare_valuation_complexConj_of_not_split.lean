-- Prove2me | Theorems.hex_f8.hex_86.Thm_GlobalTheory_SplitOfSquare_valuation_complexConj_of_not_split
-- name    : GlobalTheory.SplitOfSquare.valuation_complexConj_of_not_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:09:10.290244+00:00
-- url     : https://prove2.me/theorems/f88614e0-c221-5b82-bedf-041985b31c17
-- title:
--   Split Of Square: valuation complex Conj of not split
-- statement:
--   The Split Of Square construction uses the valuation complex Conj of not split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuationComplexConjOfNotSplit.lean#L68-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuationComplexConjOfNotSplit.lean#L68-L104

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_3d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_WithZeroEqOfLeExpIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuationComplexConjOfNotSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.SplitOfSquare

theorem GlobalTheory.SplitOfSquare.valuation_complexConj_of_not_split {L : Type} [Field L] [NumberField L] [IsCMField L]
    (w : HeightOneSpectrum (𝓞 L)) (hw : ¬ IsSplitAt w) (y : L) :
    w.valuation L (IsCMField.complexConj L y) = w.valuation L y := by sorry

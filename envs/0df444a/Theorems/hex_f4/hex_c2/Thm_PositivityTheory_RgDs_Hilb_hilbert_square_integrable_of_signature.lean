-- Prove2me | Theorems.hex_f4.hex_c2.Thm_PositivityTheory_RgDs_Hilb_hilbert_square_integrable_of_signature
-- name    : PositivityTheory.RgDs.Hilb.hilbert_square_integrable_of_signature
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:45:07.977379+00:00
-- url     : https://prove2.me/theorems/f4c2e4ec-8f3d-562c-bf3d-66f9fc20c1fa
-- title:
--   Hilb: hilbert square integrable of signature
-- statement:
--   The Hilb construction uses the hilbert square integrable of signature property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/DiscreteSeries/DiscreteSeriesCovers/DiscreteSeriesHilbert/HilbertSquareIntegrableOfSignature.lean#L136-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/DiscreteSeries/DiscreteSeriesCovers/DiscreteSeriesHilbert/HilbertSquareIntegrableOfSignature.lean#L136-L139

import Definitions.hex_78.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_StepSqInt
import Definitions.hex_55.hex_a4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamMemLpOfNe
import Definitions.hex_b1.hex_4c.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_HilbertSquareIntegrableOfSignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgDs PositivityTheory.RgDs.Hilb
open ReciprocityTheory.ChartRestriction.DS

theorem PositivityTheory.RgDs.Hilb.hilbert_square_integrable_of_signature : StepSig → StepSqInt := by sorry

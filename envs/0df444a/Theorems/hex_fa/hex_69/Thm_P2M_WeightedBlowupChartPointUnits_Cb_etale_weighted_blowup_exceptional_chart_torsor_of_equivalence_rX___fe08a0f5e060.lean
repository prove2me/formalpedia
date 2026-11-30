-- Prove2me | Theorems.hex_fa.hex_69.Thm_P2M_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_rX___fe08a0f5e060
-- name    : P2M_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_rX___fe08a0f5e060
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:07:53.116728+00:00
-- url     : https://prove2.me/theorems/fa69a0e3-10c8-555e-b9d1-6631d0eee50a
-- title:
--   P2 M Weighted Blowup Chart Point Units Cb etale weighted blowup exceptional chart torsor of equivalence r X   fe08a0f5e060: P2 M Weighted Blowup Chart Point Units Cb etale weighted blowup exceptional
-- statement:
--   The P2 M Weighted Blowup Chart Point Units Cb etale weighted blowup exceptional chart torsor of equivalence r X   fe08a0f5e060 construction uses the P2 M Weighted Blowup Chart Point Units Cb etale weighted blowup exceptional chart torsor of equivalence r X   fe08a0f5e060 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerExtensions/EtaleWeightedBlowupExceptionalChartTorsorOfEquiv.lean#L276-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerExtensions/EtaleWeightedBlowupExceptionalChartTorsorOfEquiv.lean#L276-L280

import Mathlib
import Definitions.hex_2a.hex_fb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWEqvLPf
import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Definitions.hex_15.hex_86.Def_Development_EtaleCohomology_KummerExtensions_EtaleWeightedBlowupExceptionalChartTorsorOfEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
open WeightedBlowupChartPointUnits WeightedBlowupChartPointUnits.Cb WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
variable {d : ℕ} {R : Type} [CommRing R]

theorem P2M_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_rX___fe08a0f5e060 (I : Ideal (MvPolynomial (Fin d) R)) (hI : Ideal.span (Set.range MvPolynomial.X) = I)
    {n : SimplexCategoryᵒᵖ} {T : Scheme.{0}ᵒᵖ} (x : ((Xs d R).obj n).obj T) :
    evS (rX I hI) n T x ≫ (off (MvPolynomial (Fin d) R) I).ι = ptW (xa x) := by sorry

alias «WeightedBlowupChartPointUnits».«Cb».«etale_weighted_blowup_exceptional_chart_torsor_of_equivalence».«rX_ι» := P2M_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_rX___fe08a0f5e060

-- Prove2me | Theorems.hex_de.hex_53.Thm_LateralTheory_E_H2CurveOrder_KummerH0Surjection_etale_units_degree_zero_cohomology_of_natural_iso_and_surjective
-- name    : LateralTheory.E.H2CurveOrder.KummerH0Surjection.etale_units_degree_zero_cohomology_of_natural_iso_and_surjective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:36:01.523645+00:00
-- url     : https://prove2.me/theorems/de53cc29-9aff-5b5a-8e6a-c13a79adc4d7
-- title:
--   Kummer H0 Surjection: etale units degree zero cohomology of natural iso and surjective
-- statement:
--   The Kummer H0 Surjection construction uses the etale units degree zero cohomology of natural iso and surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/KummerH0Surjection.lean#L86-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/KummerH0Surjection.lean#L86-L106

import Definitions.hex_16.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSeqPf
import Definitions.hex_19.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_KummerH0Surjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf
open CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.KummerH0Surjection

theorem LateralTheory.E.H2CurveOrder.KummerH0Surjection.etale_units_degree_zero_cohomology_of_natural_iso_and_surjective (hN : EtaleDegreeZeroCohomologyNaturallyIsoToSections) (hS : LeafGmSecSurj) : EtaleUnitsDegreeZeroCohomologySurjectiveFromRingUnits := by sorry

-- Prove2me | Theorems.hex_09.hex_6b.Thm_Exchangeability_DeFinetti_ViaMartingale_comap_consRV_eq_sup
-- name    : Exchangeability.DeFinetti.ViaMartingale.comap_consRV_eq_sup
-- status  : Proved
-- author  : @timmy
-- created : 2026-12-01T16:16:14.279241+00:00
-- url     : https://prove2.me/theorems/096bcf7f-6867-5c9f-8f0e-9c0b1bf9e976
-- title:
--   Exchangeability.DeFinetti.ViaMartingale.comap consRV eq sup
-- statement:
--   Theorem `Exchangeability.DeFinetti.ViaMartingale.comap_consRV_eq_sup` from the Lean 4 formalization of exchangeability and de Finetti's theorem. Statement is taken unchanged from the source library; it is a genuine mathematical result about exchangeable sequences and conditional i.i.d. structure.
-- source:
--   https://github.com/cameronfreer/exchangeability

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Definitions.hex_66.hex_ca.Def_Exchangeability_Contractability
import Definitions.hex_d8.hex_21.Def_Exchangeability_Core
import Definitions.hex_61.hex_30.Def_Exchangeability_DeFinetti_ViaMartingale_ShiftOperations
import Definitions.hex_22.hex_73.Def_Exchangeability_PathSpace_CylinderHelpers
import Definitions.hex_cb.hex_4d.Def_Exchangeability_PathSpace_Shift
import Definitions.hex_63.hex_b9.Def_Exchangeability_Probability_CondIndep_Basic
import Definitions.hex_aa.hex_77.Def_Exchangeability_Probability_InfiniteProduct
import Definitions.hex_b9.hex_0f.Def_Exchangeability_Tail_TailSigma
import Definitions.hex_79.hex_90.Def_Exchangeability_Util_StrictMono

set_option autoImplicit true

theorem Exchangeability.DeFinetti.ViaMartingale.comap_consRV_eq_sup
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (x : Ω → α) (t : Ω → ℕ → α) :
    MeasurableSpace.comap (consRV x t) inferInstance =
    MeasurableSpace.comap x inferInstance ⊔ MeasurableSpace.comap t inferInstance := by sorry

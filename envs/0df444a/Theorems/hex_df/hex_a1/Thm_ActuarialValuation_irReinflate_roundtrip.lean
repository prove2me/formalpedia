-- Prove2me | Theorems.hex_df.hex_a1.Thm_ActuarialValuation_irReinflate_roundtrip
-- name    : ActuarialValuation.irReinflate_roundtrip
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T19:02:01.164881+00:00
-- url     : https://prove2.me/theorems/dfa13003-b76c-45ab-b056-479186317362
-- title:
--   Inflation indices and real-claims transformations: irReinflate_roundtrip
-- statement:
--   Re-inflated projected claims convert back to the identical real amount. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   C^{\text{real}}_{i,j}=C_{i,j}\frac{I_{\text{base}}}{I_{i+j}}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 382. Institute and Faculty of Actuaries, High-level Methods for Incorporating Changing Inflation into Claims Reserve Estimates, https://vle.actuaries.org.uk/pluginfile.php/168696/mod_resource/content/1/Reserving%20During%20Volatile%20Inflation%20v1.9.pdf; IFoA Claims Reserving report, https://www.actuaries.org.uk/system/files/documents/pdf/0353-0413.pdf. Parent topic: Inflation-adjusted incremental triangle with calendar-year indices, de-inflation, development and reinflation; claim-frequency and average-cost ultimate reserve reconciliation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.actuaries.org.uk/system/files/documents/pdf/0353-0413.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_ff.hex_08.Def_actuarial_irDeflate
import Definitions.hex_a5.hex_19.Def_actuarial_irReinflate

namespace ActuarialValuation

theorem irReinflate_roundtrip (claim base future : ℝ) (hb : base≠0) (hf : future≠0) : irDeflate (irReinflate claim future base) base future=claim := by sorry

end ActuarialValuation

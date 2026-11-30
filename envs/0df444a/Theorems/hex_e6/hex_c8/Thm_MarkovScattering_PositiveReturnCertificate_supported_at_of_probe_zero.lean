-- Prove2me | Theorems.hex_e6.hex_c8.Thm_MarkovScattering_PositiveReturnCertificate_supported_at_of_probe_zero
-- name    : MarkovScattering.PositiveReturnCertificate.supported_at_of_probe_zero
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:03:17.986904+00:00
-- url     : https://prove2.me/theorems/e6c8ea57-75e5-5554-8353-c19c1336b1ec
-- title:
--   A zero four-setting probe identifies every positive-weight pole
-- statement:
--   For a finite mixture with nonnegative weights and all poles below one, a zero probe at r forces each positive-weight pole to equal r. Zero-weight poles are unrestricted.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/PositiveReturnCertificate.lean#L77-L95

import Definitions.hex_60.hex_c8.Def_MarkovScattering_PositiveReturnCertificate
import Theorems.hex_5d.hex_6b.Thm_MarkovScattering_PositiveReturnCertificate_probe_mode
open MarkovScattering.PositiveReturnCertificate
open scoped BigOperators

theorem MarkovScattering.PositiveReturnCertificate.supported_at_of_probe_zero {ι : Type*} [Fintype ι]
    (r a : ℝ) (w c : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, c i < 1)
    (hz : probe r (readout a w c) = 0) :
    ∀ i, 0 < w i → c i = r := by sorry

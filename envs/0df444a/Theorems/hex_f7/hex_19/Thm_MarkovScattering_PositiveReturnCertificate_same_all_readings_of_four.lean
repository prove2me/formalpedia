-- Prove2me | Theorems.hex_f7.hex_19.Thm_MarkovScattering_PositiveReturnCertificate_same_all_readings_of_four
-- name    : MarkovScattering.PositiveReturnCertificate.same_all_readings_of_four
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:04:07.000331+00:00
-- url     : https://prove2.me/theorems/f7191f49-be5a-5805-a1a5-86c6a3f4f0b4
-- title:
--   Four positive readings determine a single-mode response everywhere
-- statement:
--   Suppose a finite positive mixture with poles below one matches a single-pole model with pole below one at 1/4, 1/2, 3/4 and 1. The responses agree everywhere they are defined. Lean uses totalized real division and also gives equality under that convention at singular settings.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/PositiveReturnCertificate.lean#L97-L131

import Definitions.hex_60.hex_c8.Def_MarkovScattering_PositiveReturnCertificate
import Theorems.hex_5d.hex_6b.Thm_MarkovScattering_PositiveReturnCertificate_probe_mode
import Theorems.hex_e6.hex_c8.Thm_MarkovScattering_PositiveReturnCertificate_supported_at_of_probe_zero
open MarkovScattering.PositiveReturnCertificate
open scoped BigOperators

theorem MarkovScattering.PositiveReturnCertificate.same_all_readings_of_four {ι : Type*} [Fintype ι]
    (r a b d : ℝ) (w c : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, c i < 1) (hr : r < 1)
    (h1 : readout a w c (1/4) = b + d * mode r (1/4))
    (h2 : readout a w c (1/2) = b + d * mode r (1/2))
    (h3 : readout a w c (3/4) = b + d * mode r (3/4))
    (h4 : readout a w c 1 = b + d * mode r 1) :
    ∀ s : ℝ, readout a w c s = b + d * mode r s := by sorry

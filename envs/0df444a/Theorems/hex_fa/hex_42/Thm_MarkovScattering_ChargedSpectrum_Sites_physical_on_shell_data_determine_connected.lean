-- Prove2me | Theorems.hex_fa.hex_42.Thm_MarkovScattering_ChargedSpectrum_Sites_physical_on_shell_data_determine_connected
-- name    : MarkovScattering.ChargedSpectrum.Sites.physical_on_shell_data_determine_connected
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:58:43.522138+00:00
-- url     : https://prove2.me/theorems/fa42bb48-7dd0-546b-b384-8aab96b21a33
-- title:
--   Signed real on-shell calibration determines every connected finite-regulator coefficient
-- statement:
--   Take two finite shared-site cubic models in the same labelled mode coordinates, with equal masses and signed four-leg calibration arrays. Assume nonnegative masses and offset, positive scale, and that analysis in each frame is weighted conjugate synthesis. The calibration has real COM momenta at common invariants. There is one permutation of the hidden sites that matches the two kernels and weights and makes every connected coefficient equal, for every number of external fields, cubic order, common finite regulator matrix, and modal source.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ChargedSpectrumConnected.lean#L337-L352

import Definitions.hex_25.hex_f8.Def_MarkovScatteringCharged_ChargedSpectrumConnected

open MarkovScattering MarkovScattering.ChargedSpectrum.Sites
open MarkovScattering.ChargedSpectrum.Perturbation
open Matrix
noncomputable section
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable {P Q : Matrix A A ℂ}

theorem MarkovScattering.ChargedSpectrum.Sites.physical_on_shell_data_determine_connected (F : Frame P) (H : Frame Q)
    (offset scale : ℝ) (hmid : 0 ≤ offset) (hs : 0 < scale)
    (hpos : ∀ a, 0 ≤ F.mass offset scale a)
    (mass : F.mass offset scale = H.mass offset scale)
    (readings : F.physicalRead offset scale = H.physicalRead offset scale)
    (π ρ : A → ℝ) (hF : ∀ a x, F.analyze a x = star (F.synth x a)*(π x : ℂ))
    (hH : ∀ a x, H.analyze a x = star (H.synth x a)*(ρ x : ℂ)) :
    let μ := F.mass offset scale
    let s := commonPhysicalEnergy μ offset
    (∀ a b c, PhysicalProbe (μ b) offset (μ c) (μ a) s (-s/2)) ∧
      ∃ E : A ≃ A, (∀ x y, Q x y = P (E x) (E y)) ∧ (∀ x, ρ x = π (E x)) ∧
        ∀ (n v : ℕ) (T : Matrix B B ℂ) (source : Fin n → B → A → ℂ),
          connectedCoefficient n v T Q ρ offset scale (H.siteSource source) =
            connectedCoefficient n v T P π offset scale (F.siteSource source) := by sorry

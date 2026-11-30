-- Prove2me | Theorems.hex_ff.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftMap_monomial_eq_X_pow_d0c3bcb9fbf3
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftMap_monomial_eq_X_pow_d0c3bcb9fbf3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:24.866977+00:00
-- url     : https://prove2.me/theorems/ff7cf781-481d-500a-946e-2855436a77c3
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Lift Map monomial eq X pow d0c3bcb9fbf3: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Lift
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Lift Map monomial eq X pow d0c3bcb9fbf3 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Lift Map monomial eq X pow d0c3bcb9fbf3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L77-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L77-L83

import Mathlib
import Definitions.hex_14.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftVal
import Definitions.hex_98.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsWeightedHomogeneousAevalOfHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing blockWeight gradedPiece hilbFn)
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] (ι : K → Type)
variable (R : Type*) [CommRing R]
variable {ι R}
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftMap_monomial_eq_X_pow_d0c3bcb9fbf3 (W : Ideal (MRing ι R)) (d : (Σ k, segreIdx ι k) →₀ ℕ) (r : R) :
    segreLiftMap ι R W (monomial d r) = Polynomial.X ^ Finsupp.weight (segreTDeg ι) d *
      Polynomial.C (Ideal.Quotient.mk W (segreFlat ι R (monomial d r))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«segreLiftMap_monomial_eq_X_pow» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftMap_monomial_eq_X_pow_d0c3bcb9fbf3

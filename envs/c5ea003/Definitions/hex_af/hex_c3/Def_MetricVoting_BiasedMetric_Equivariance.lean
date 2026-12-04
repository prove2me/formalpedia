-- Prove2me | Definitions.hex_af.hex_c3.Def_MetricVoting_BiasedMetric_Equivariance
-- name    : MetricVoting_BiasedMetric_Equivariance
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:59:18.593782+00:00
-- url     : https://prove2.me/theorems/afc39f2d-77e7-5fd2-8475-9462e8cc5c13
-- title:
--   Equivariance of the biased-metric energy
-- statement:
--   The first formalization stage treats the cited biased-metric characterization
--   as a theorem argument.  Profile distortion is label-invariant, so two instances
--   of that characterization imply that `lambda` and the ordered-list energy are
--   label-invariant as well.  No global axiom is introduced.

import Definitions.hex_79.hex_eb.Def_MetricVoting_BiasedMetric_Characterization
import Definitions.hex_7c.hex_e0.Def_MetricVoting_SocialChoice_Equivariance

/-!
# Equivariance of the biased-metric energy

The first formalization stage treats the cited biased-metric characterization
as a theorem argument.  Profile distortion is label-invariant, so two instances
of that characterization imply that `lambda` and the ordered-list energy are
label-invariant as well.  No global axiom is introduced.
-/

set_option autoImplicit false

namespace MetricVoting.BiasedMetric

open scoped ENNReal

noncomputable section

universe u u' v v'

variable {V : Type u} {W : Type u'} {C : Type v} {D : Type v'}
variable [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
variable [Fintype C] [Nonempty C] [Fintype D] [Nonempty D]

/-- The biased-metric value is invariant whenever the ordinal relations of two
profiles are identified by voter and candidate equivalences, conditional only
on the cited characterization at those profiles. -/
theorem lambda_equiv_of_characterization
    (eV : W ≃ V) (eC : C ≃ D) (σ : Profile V C) (τ : Profile W D)
    (hrank : ∀ w a b,
      τ.RanksAbove w a b ↔ σ.RanksAbove (eV w) (eC.symm a) (eC.symm b))
    (hchar : CharacterizationAt σ)
    (hchar' : CharacterizationAt τ)
    (p : Lottery C) :
    lambda τ (p.map eC) = lambda σ p := by
  have hdist :
      profileDistortion τ (p.map eC) = profileDistortion σ p :=
    profileDistortion_equiv eV eC σ τ hrank p
  rw [hchar' (p.map eC), hchar p] at hdist
  have hmul :
      2 * lambda τ (p.map eC) = 2 * lambda σ p :=
    (ENNReal.add_right_inj (a := (1 : ENNReal)) (by norm_num)).mp hdist
  exact (ENNReal.mul_right_inj (a := (2 : ENNReal)) (by norm_num) (by norm_num)).mp hmul

/-- Canonical relabeling specialization of
`lambda_equiv_of_characterization`. -/
theorem lambda_relabel_of_characterization
    (eV : W ≃ V) (eC : C ≃ D) (σ : Profile V C)
    (hchar : CharacterizationAt σ)
    (hchar' : CharacterizationAt (Profile.relabel eV eC σ))
    (p : Lottery C) :
    lambda (Profile.relabel eV eC σ) (p.map eC) = lambda σ p :=
  lambda_equiv_of_characterization eV eC σ (Profile.relabel eV eC σ)
    (Profile.ranksAbove_relabel_symm eV eC σ) hchar hchar' p

/-- Ordered-list specialization of `lambda_relabel_of_characterization`. -/
theorem listLambda_relabel_of_characterization {K : ℕ}
    (eV : W ≃ V) (eC : C ≃ D) (σ : Profile V C)
    (hchar : CharacterizationAt σ)
    (hchar' : CharacterizationAt (Profile.relabel eV eC σ))
    (L : KList K C) (hK : 0 < K) :
    listLambda (Profile.relabel eV eC σ) (KList.relabel eC L) hK =
      listLambda σ L hK := by
  unfold listLambda
  rw [KList.toLottery_relabel]
  exact lambda_relabel_of_characterization eV eC σ hchar hchar' (L.toLottery hK)

/-- Voter-relabeling specialization, with the candidate labels fixed. -/
theorem listLambda_relabelVoters_of_characterization {K : ℕ}
    (eV : W ≃ V) (σ : Profile V C)
    (hchar : CharacterizationAt σ)
    (hchar' : CharacterizationAt (Profile.relabelVoters eV σ))
    (L : KList K C) (hK : 0 < K) :
    listLambda (Profile.relabelVoters eV σ) L hK = listLambda σ L hK := by
  unfold listLambda
  have h := lambda_equiv_of_characterization eV (Equiv.refl C) σ
    (Profile.relabelVoters eV σ) (fun _ _ _ ↦ Iff.rfl)
    hchar hchar' (L.toLottery hK)
  have hid : (L.toLottery hK).map (Equiv.refl C) = L.toLottery hK := by
    simpa only using PMF.map_id (L.toLottery hK)
  rw [hid] at h
  exact h

end

end MetricVoting.BiasedMetric



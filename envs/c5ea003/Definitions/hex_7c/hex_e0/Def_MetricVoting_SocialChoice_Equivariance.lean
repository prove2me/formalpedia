-- Prove2me | Definitions.hex_7c.hex_e0.Def_MetricVoting_SocialChoice_Equivariance
-- name    : MetricVoting_SocialChoice_Equivariance
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:34:56.915689+00:00
-- url     : https://prove2.me/theorems/7ce0ab81-5563-5700-814d-c431b2b7dacb
-- title:
--   Relabeling finite profiles and metric-voting instances
-- statement:
--   Voter and candidate labels carry no mathematical information.  This file
--   defines their actions by equivalences and proves that profile distortion is
--   invariant under the simultaneous relabeling.  The result is used to state the
--   Gibbs rule's anonymity and neutrality as ordinary equivariance theorems.

import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Definitions.hex_a7.hex_ba.Def_MetricVoting_SocialChoice_Metric

/-!
# Relabeling finite profiles and metric-voting instances

Voter and candidate labels carry no mathematical information.  This file
defines their actions by equivalences and proves that profile distortion is
invariant under the simultaneous relabeling.  The result is used to state the
Gibbs rule's anonymity and neutrality as ordinary equivariance theorems.
-/

set_option autoImplicit false

namespace MetricVoting

open scoped BigOperators ENNReal

noncomputable section

universe u u' v v'

namespace Preference

variable {C : Type v} {D : Type v'}

/-- Transport a strict linear ranking along a candidate equivalence. -/
@[reducible]
def relabel (e : C ≃ D) (r : Preference C) : Preference D := by
  classical
  letI : LinearOrder C := r
  exact e.symm.linearOrder

@[simp]
theorem ranksAbove_relabel (e : C ≃ D) (r : Preference C) (a b : C) :
    (relabel e r).ranksAbove (e a) (e b) ↔ r.ranksAbove a b := by
  classical
  change @LT.lt D (relabel e r).toLT (e a) (e b) ↔ @LT.lt C r.toLT a b
  change @LT.lt C r.toLT (e.symm (e a)) (e.symm (e b)) ↔ @LT.lt C r.toLT a b
  simp

@[simp]
theorem ranksAbove_relabel_symm (e : C ≃ D) (r : Preference C) (a b : D) :
    (relabel e r).ranksAbove a b ↔ r.ranksAbove (e.symm a) (e.symm b) := by
  simpa using ranksAbove_relabel e r (e.symm a) (e.symm b)

end Preference

namespace Profile

variable {V : Type u} {W : Type u'} {C : Type v} {D : Type v'}

/-- Relabel voters by precomposition.  The equivalence points from the new
voter labels to the old voter labels. -/
@[reducible]
def relabelVoters (e : W ≃ V) (σ : Profile V C) : Profile W C :=
  fun w ↦ σ (e w)

/-- Relabel every candidate in every reported ranking. -/
@[reducible]
def relabelCandidates (e : C ≃ D) (σ : Profile V C) : Profile V D :=
  fun voter ↦ Preference.relabel e (σ voter)

/-- Simultaneously relabel voters and candidates. -/
@[reducible]
def relabel (eV : W ≃ V) (eC : C ≃ D) (σ : Profile V C) : Profile W D :=
  relabelCandidates eC (relabelVoters eV σ)

@[simp]
theorem ranksAbove_relabelVoters (e : W ≃ V) (σ : Profile V C)
    (w : W) (a b : C) :
    (relabelVoters e σ).RanksAbove w a b ↔ σ.RanksAbove (e w) a b :=
  Iff.rfl

@[simp]
theorem ranksAbove_relabelCandidates (e : C ≃ D) (σ : Profile V C)
    (voter : V) (a b : C) :
    (relabelCandidates e σ).RanksAbove voter (e a) (e b) ↔
      σ.RanksAbove voter a b := by
  exact Preference.ranksAbove_relabel e (σ voter) a b

@[simp]
theorem ranksAbove_relabel (eV : W ≃ V) (eC : C ≃ D) (σ : Profile V C)
    (w : W) (a b : C) :
    (relabel eV eC σ).RanksAbove w (eC a) (eC b) ↔
      σ.RanksAbove (eV w) a b := by
  exact Preference.ranksAbove_relabel eC (σ (eV w)) a b

@[simp]
theorem ranksAbove_relabel_symm (eV : W ≃ V) (eC : C ≃ D)
    (σ : Profile V C) (w : W) (a b : D) :
    (relabel eV eC σ).RanksAbove w a b ↔
      σ.RanksAbove (eV w) (eC.symm a) (eC.symm b) := by
  simpa using ranksAbove_relabel eV eC σ w (eC.symm a) (eC.symm b)

end Profile

namespace KList

variable {K : ℕ} {C : Type v} {D : Type v'}

/-- Relabel every entry of an ordered candidate list. -/
def relabel (e : C ≃ D) (L : KList K C) : KList K D :=
  fun i ↦ e (L i)

/-- Relabeling lists is itself an equivalence of finite state spaces. -/
def relabelEquiv (e : C ≃ D) : KList K C ≃ KList K D :=
  Equiv.arrowCongr (Equiv.refl (Fin K)) e

@[simp]
theorem relabelEquiv_apply (e : C ≃ D) (L : KList K C) :
    relabelEquiv (K := K) e L = relabel e L := by
  rfl

@[simp]
theorem relabel_apply (e : C ≃ D) (L : KList K C) (i : Fin K) :
    relabel e L i = e (L i) :=
  rfl

theorem toLottery_relabel [Fintype C] [Fintype D]
    (e : C ≃ D) (L : KList K C) (hK : 0 < K) :
    (relabel e L).toLottery hK = (L.toLottery hK).map e := by
  unfold relabel toLottery
  rw [PMF.map_comp]
  rfl

end KList

namespace Lottery

variable {C : Type v} {D : Type v'}

/-- The mass of a pushed-forward PMF at the image of a point under an
equivalence is the original mass. -/
@[simp]
theorem map_equiv_apply (e : C ≃ D) (p : Lottery C) (c : C) :
    p.map e (e c) = p c := by
  classical
  rw [PMF.map_apply]
  calc
    (∑' a : C, if e c = e a then p a else 0) =
        (if e c = e c then p c else 0) := by
      apply tsum_eq_single c
      intro b hbc
      by_cases hcb : e c = e b
      · exact (hbc (e.injective hcb).symm).elim
      · simp [hcb]
    _ = p c := by simp

@[simp]
theorem realMass_map_equiv (e : C ≃ D) (p : Lottery C) (c : C) :
    realMass (p.map e) (e c) = realMass p c := by
  exact congrArg ENNReal.toReal (map_equiv_apply e p c)

@[simp]
theorem map_equiv_symm (e : C ≃ D) (p : Lottery C) :
    (p.map e).map e.symm = p := by
  rw [PMF.map_comp]
  simpa only [Function.comp_def, e.symm_apply_apply] using PMF.map_id p

@[simp]
theorem map_refl (p : Lottery C) : p.map (Equiv.refl C) = p := by
  simpa only using PMF.map_id p

end Lottery

namespace ConsistentPseudoMetric

variable {V : Type u} {W : Type u'} {C : Type v} {D : Type v'}
variable {σ : Profile V C}

/-- Pull a consistent pseudometric back along simultaneous voter and candidate
equivalences when the two profiles have the corresponding ordinal relations. -/
def pullback {τ : Profile W D} (d : ConsistentPseudoMetric σ)
    (eV : W ≃ V) (eC : C ≃ D)
    (hrank : ∀ w a b,
      τ.RanksAbove w a b ↔ σ.RanksAbove (eV w) (eC.symm a) (eC.symm b)) :
    ConsistentPseudoMetric τ where
  space := PseudoMetricSpace.induced (Equiv.sumCongr eV eC.symm) d.space
  consistent := by
    intro w a b hab
    have hold : σ.RanksAbove (eV w) (eC.symm a) (eC.symm b) :=
      (hrank w a b).mp hab
    simpa [pseudoDistance] using d.ordinal_consistency hold

/-- Pullback specialized to the canonical relabeled profile. -/
def relabel (d : ConsistentPseudoMetric σ) (eV : W ≃ V) (eC : C ≃ D) :
    ConsistentPseudoMetric (Profile.relabel eV eC σ) :=
  pullback d eV eC (Profile.ranksAbove_relabel_symm eV eC σ)

@[simp]
theorem pullback_voterCandidateDistance {τ : Profile W D}
    (d : ConsistentPseudoMetric σ) (eV : W ≃ V) (eC : C ≃ D)
    (hrank : ∀ w a b,
      τ.RanksAbove w a b ↔ σ.RanksAbove (eV w) (eC.symm a) (eC.symm b))
    (w : W) (c : C) :
    (pullback d eV eC hrank).voterCandidateDistance w (eC c) =
      d.voterCandidateDistance (eV w) c := by
  unfold voterCandidateDistance distance
  change pseudoDistance d.space
      ((Equiv.sumCongr eV eC.symm) (Sum.inl w))
      ((Equiv.sumCongr eV eC.symm) (Sum.inr (eC c))) =
    pseudoDistance d.space (Sum.inl (eV w)) (Sum.inr c)
  simp

@[simp]
theorem pullback_candidateDistance {τ : Profile W D}
    (d : ConsistentPseudoMetric σ) (eV : W ≃ V) (eC : C ≃ D)
    (hrank : ∀ w a b,
      τ.RanksAbove w a b ↔ σ.RanksAbove (eV w) (eC.symm a) (eC.symm b))
    (a b : C) :
    (pullback d eV eC hrank).candidateDistance (eC a) (eC b) =
      d.candidateDistance a b := by
  unfold candidateDistance distance
  change pseudoDistance d.space
      ((Equiv.sumCongr eV eC.symm) (Sum.inr (eC a)))
      ((Equiv.sumCongr eV eC.symm) (Sum.inr (eC b))) =
    pseudoDistance d.space (Sum.inr a) (Sum.inr b)
  simp

@[simp]
theorem relabel_voterCandidateDistance (d : ConsistentPseudoMetric σ)
    (eV : W ≃ V) (eC : C ≃ D) (w : W) (c : C) :
    (d.relabel eV eC).voterCandidateDistance w (eC c) =
      d.voterCandidateDistance (eV w) c := by
  exact pullback_voterCandidateDistance d eV eC
    (Profile.ranksAbove_relabel_symm eV eC σ) w c

@[simp]
theorem relabel_candidateDistance (d : ConsistentPseudoMetric σ)
    (eV : W ≃ V) (eC : C ≃ D) (a b : C) :
    (d.relabel eV eC).candidateDistance (eC a) (eC b) =
      d.candidateDistance a b := by
  exact pullback_candidateDistance d eV eC
    (Profile.ranksAbove_relabel_symm eV eC σ) a b

end ConsistentPseudoMetric

section Costs

variable {V : Type u} {W : Type u'} {C : Type v} {D : Type v'}
variable [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
variable [Fintype C] [Nonempty C] [Fintype D] [Nonempty D]
variable {σ : Profile V C}

@[simp]
theorem candidateSocialCost_pullback {τ : Profile W D}
    (d : ConsistentPseudoMetric σ) (eV : W ≃ V) (eC : C ≃ D)
    (hrank : ∀ w a b,
      τ.RanksAbove w a b ↔ σ.RanksAbove (eV w) (eC.symm a) (eC.symm b))
    (c : C) :
    candidateSocialCost (ConsistentPseudoMetric.pullback d eV eC hrank) (eC c) =
      candidateSocialCost d c := by
  unfold candidateSocialCost
  rw [Fintype.sum_equiv eV]
  · rw [Fintype.card_congr eV]
  · intro w
    exact ConsistentPseudoMetric.pullback_voterCandidateDistance d eV eC hrank w c

theorem optimalSocialCost_pullback {τ : Profile W D}
    (d : ConsistentPseudoMetric σ) (eV : W ≃ V) (eC : C ≃ D)
    (hrank : ∀ w a b,
      τ.RanksAbove w a b ↔ σ.RanksAbove (eV w) (eC.symm a) (eC.symm b)) :
    optimalSocialCost (ConsistentPseudoMetric.pullback d eV eC hrank) =
      optimalSocialCost d := by
  let d' := ConsistentPseudoMetric.pullback d eV eC hrank
  apply le_antisymm
  · obtain ⟨c, hc⟩ := exists_optimalCandidate d
    calc
      optimalSocialCost d' ≤ candidateSocialCost d' (eC c) :=
        optimalSocialCost_le d' (eC c)
      _ = candidateSocialCost d c := candidateSocialCost_pullback d eV eC hrank c
      _ = optimalSocialCost d := hc
  · obtain ⟨c, hc⟩ := exists_optimalCandidate d'
    calc
      optimalSocialCost d ≤ candidateSocialCost d (eC.symm c) :=
        optimalSocialCost_le d (eC.symm c)
      _ = candidateSocialCost d' c := by
        simpa [d'] using
          (candidateSocialCost_pullback d eV eC hrank (eC.symm c)).symm
      _ = optimalSocialCost d' := hc

@[simp]
theorem lotterySocialCost_pullback {τ : Profile W D}
    (d : ConsistentPseudoMetric σ) (eV : W ≃ V) (eC : C ≃ D)
    (hrank : ∀ w a b,
      τ.RanksAbove w a b ↔ σ.RanksAbove (eV w) (eC.symm a) (eC.symm b))
    (p : Lottery C) :
    lotterySocialCost (ConsistentPseudoMetric.pullback d eV eC hrank) (p.map eC) =
      lotterySocialCost d p := by
  unfold lotterySocialCost Lottery.expectation
  rw [Fintype.sum_equiv eC]
  intro c
  simp [candidateSocialCost_pullback d eV eC hrank]

@[simp]
theorem distortionRatio_pullback {τ : Profile W D}
    (d : ConsistentPseudoMetric σ) (eV : W ≃ V) (eC : C ≃ D)
    (hrank : ∀ w a b,
      τ.RanksAbove w a b ↔ σ.RanksAbove (eV w) (eC.symm a) (eC.symm b))
    (p : Lottery C) :
    distortionRatio (ConsistentPseudoMetric.pullback d eV eC hrank) (p.map eC) =
      distortionRatio d p := by
  simp [distortionRatio, lotterySocialCost_pullback d eV eC hrank,
    optimalSocialCost_pullback d eV eC hrank]

@[simp]
theorem candidateSocialCost_relabel
    (d : ConsistentPseudoMetric σ) (eV : W ≃ V) (eC : C ≃ D) (c : C) :
    candidateSocialCost (d.relabel eV eC) (eC c) = candidateSocialCost d c :=
  candidateSocialCost_pullback d eV eC
    (Profile.ranksAbove_relabel_symm eV eC σ) c

theorem optimalSocialCost_relabel
    (d : ConsistentPseudoMetric σ) (eV : W ≃ V) (eC : C ≃ D) :
    optimalSocialCost (d.relabel eV eC) = optimalSocialCost d :=
  optimalSocialCost_pullback d eV eC
    (Profile.ranksAbove_relabel_symm eV eC σ)

@[simp]
theorem lotterySocialCost_relabel
    (d : ConsistentPseudoMetric σ) (eV : W ≃ V) (eC : C ≃ D)
    (p : Lottery C) :
    lotterySocialCost (d.relabel eV eC) (p.map eC) = lotterySocialCost d p :=
  lotterySocialCost_pullback d eV eC
    (Profile.ranksAbove_relabel_symm eV eC σ) p

@[simp]
theorem distortionRatio_relabel
    (d : ConsistentPseudoMetric σ) (eV : W ≃ V) (eC : C ≃ D)
    (p : Lottery C) :
    distortionRatio (d.relabel eV eC) (p.map eC) = distortionRatio d p :=
  distortionRatio_pullback d eV eC
    (Profile.ranksAbove_relabel_symm eV eC σ) p

/-- Worst-case profile distortion is invariant whenever two profiles have
ordinal relations identified by voter and candidate equivalences. -/
theorem profileDistortion_equiv
    (eV : W ≃ V) (eC : C ≃ D) (σ : Profile V C) (τ : Profile W D)
    (hrank : ∀ w a b,
      τ.RanksAbove w a b ↔ σ.RanksAbove (eV w) (eC.symm a) (eC.symm b))
    (p : Lottery C) :
    profileDistortion τ (p.map eC) = profileDistortion σ p := by
  apply le_antisymm
  · apply iSup_le
    intro d'
    have hrankBack : ∀ v a b,
        σ.RanksAbove v a b ↔
          τ.RanksAbove (eV.symm v) (eC a) (eC b) := by
      intro v a b
      simpa using (hrank (eV.symm v) (eC a) (eC b)).symm
    let d := ConsistentPseudoMetric.pullback d' eV.symm eC.symm hrankBack
    have hp : (p.map eC).map eC.symm = p := Lottery.map_equiv_symm eC p
    have hratio :
        distortionRatio d ((p.map eC).map eC.symm) =
          distortionRatio d' (p.map eC) :=
      distortionRatio_pullback d' eV.symm eC.symm hrankBack (p.map eC)
    rw [hp] at hratio
    rw [← hratio]
    exact le_iSup (fun d0 : ConsistentPseudoMetric σ ↦ distortionRatio d0 p) d
  · apply iSup_le
    intro d
    rw [← distortionRatio_pullback d eV eC hrank p]
    exact le_iSup
      (fun d0 : ConsistentPseudoMetric τ ↦
        distortionRatio d0 (p.map eC))
      (ConsistentPseudoMetric.pullback d eV eC hrank)

/-- Worst-case profile distortion is invariant under the canonical simultaneous
relabeling of voters and candidates. -/
theorem profileDistortion_relabel
    (eV : W ≃ V) (eC : C ≃ D) (σ : Profile V C) (p : Lottery C) :
    profileDistortion (Profile.relabel eV eC σ) (p.map eC) =
      profileDistortion σ p :=
  profileDistortion_equiv eV eC σ (Profile.relabel eV eC σ)
    (Profile.ranksAbove_relabel_symm eV eC σ) p

end Costs

end

end MetricVoting



-- Prove2me | Definitions.hex_0c.hex_84.Def_MetricVoting_Gibbs_Equivariance
-- name    : MetricVoting_Gibbs_Equivariance
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:06:34.29657+00:00
-- url     : https://prove2.me/theorems/0c84adac-90a1-5491-be55-dd34cb301655
-- title:
--   Equivariance of finite Gibbs laws and the list rule
-- statement:
--   The generic results first show that relabeling a finite state space preserves
--   the partition function and pushes the Gibbs PMF forward.  The paper-facing
--   results then instantiate the state equivalence with pointwise relabeling of
--   ordered candidate lists.

import Definitions.hex_42.hex_75.Def_MetricVoting_BiasedMetric_CharacterizationProof
import Definitions.hex_af.hex_c3.Def_MetricVoting_BiasedMetric_Equivariance
import Definitions.hex_51.hex_26.Def_MetricVoting_Gibbs_Rule

/-!
# Equivariance of finite Gibbs laws and the list rule

The generic results first show that relabeling a finite state space preserves
the partition function and pushes the Gibbs PMF forward.  The paper-facing
results then instantiate the state equivalence with pointwise relabeling of
ordered candidate lists.
-/

set_option autoImplicit false

namespace MetricVoting

open scoped BigOperators ENNReal

noncomputable section

universe u u' v v' w w'

namespace Gibbs

variable {Ω : Type u} {Ω' : Type u'}

/-- A finite-energy witness transports across a state-space equivalence. -/
theorem finiteEnergy_equiv [Fintype Ω] [Fintype Ω']
    (e : Ω ≃ Ω') (E : Ω → ENNReal) (E' : Ω' → ENNReal)
    (hE : ∀ ω, E' (e ω) = E ω) (hfinite : ∃ ω, E ω ≠ ⊤) :
    ∃ ω', E' ω' ≠ ⊤ := by
  obtain ⟨ω, hω⟩ := hfinite
  exact ⟨e ω, by simpa [hE ω]⟩

/-- Raw Gibbs weights are transported pointwise by an energy-preserving state
equivalence. -/
theorem rawWeight_equiv
    (e : Ω ≃ Ω') (η : ℝ) (E : Ω → ENNReal) (E' : Ω' → ENNReal)
    (hE : ∀ ω, E' (e ω) = E ω) (ω : Ω) :
    rawWeight η E' (e ω) = rawWeight η E ω := by
  simp [rawWeight, hE ω]

/-- The finite partition function is invariant under relabeling states. -/
theorem partition_equiv [Fintype Ω] [Fintype Ω']
    (e : Ω ≃ Ω') (η : ℝ) (E : Ω → ENNReal) (E' : Ω' → ENNReal)
    (hE : ∀ ω, E' (e ω) = E ω) :
    partition η E' = partition η E := by
  unfold partition
  symm
  exact Fintype.sum_equiv e _ _ (fun ω ↦ (rawWeight_equiv e η E E' hE ω).symm)

/-- An energy-preserving equivalence pushes the Gibbs distribution forward. -/
theorem distribution_equiv [Fintype Ω] [Fintype Ω']
    (e : Ω ≃ Ω') (η : ℝ) (E : Ω → ENNReal) (E' : Ω' → ENNReal)
    (hE : ∀ ω, E' (e ω) = E ω)
    (hfinite : ∃ ω, E ω ≠ ⊤) (hfinite' : ∃ ω', E' ω' ≠ ⊤) :
    distribution η E' hfinite' = (distribution η E hfinite).map e := by
  apply PMF.ext
  intro ω'
  let ω := e.symm ω'
  have hω' : ω' = e ω := by simp [ω]
  rw [hω']
  rw [distribution_apply, Lottery.map_equiv_apply, distribution_apply]
  rw [rawWeight_equiv e η E E' hE, partition_equiv e η E E' hE]

/-- Equivariance of a two-stage Gibbs lottery under simultaneous state and
output equivalences. -/
theorem inducedLottery_equiv
    {C : Type v} {D : Type v'}
    [Fintype Ω] [Fintype Ω']
    (eΩ : Ω ≃ Ω') (eC : C ≃ D)
    (η : ℝ) (E : Ω → ENNReal) (E' : Ω' → ENNReal)
    (hE : ∀ ω, E' (eΩ ω) = E ω)
    (hfinite : ∃ ω, E ω ≠ ⊤) (hfinite' : ∃ ω', E' ω' ≠ ⊤)
    (p : Ω → Lottery C) (p' : Ω' → Lottery D)
    (hp : ∀ ω, p' (eΩ ω) = (p ω).map eC) :
    inducedLottery η E' hfinite' p' =
      (inducedLottery η E hfinite p).map eC := by
  unfold inducedLottery Lottery.kernelMixture
  rw [distribution_equiv eΩ η E E' hE hfinite hfinite']
  rw [PMF.bind_map, PMF.map_bind]
  apply congrArg (PMF.bind (distribution η E hfinite))
  funext ω
  exact hp ω

end Gibbs

section ListRule

variable {V : Type w} {W : Type w'} {C : Type v} {D : Type v'}
variable [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
variable [Fintype C] [Nonempty C] [Fintype D] [Nonempty D]

/-- Finite list energy transports to a simultaneously relabeled profile. -/
theorem finiteListEnergy_relabel {K : ℕ}
    (eV : W ≃ V) (eC : C ≃ D) (σ : Profile V C)
    (hchar : BiasedMetric.CharacterizationAt σ)
    (hchar' : BiasedMetric.CharacterizationAt (Profile.relabel eV eC σ))
    (hK : 0 < K)
    (hfinite : ∃ L : KList K C, BiasedMetric.listLambda σ L hK ≠ ⊤) :
    ∃ L' : KList K D,
      BiasedMetric.listLambda (Profile.relabel eV eC σ) L' hK ≠ ⊤ := by
  apply Gibbs.finiteEnergy_equiv (KList.relabelEquiv eC)
    (fun L ↦ BiasedMetric.listLambda σ L hK)
    (fun L ↦ BiasedMetric.listLambda (Profile.relabel eV eC σ) L hK)
  · intro L
    exact BiasedMetric.listLambda_relabel_of_characterization
      eV eC σ hchar hchar' L hK
  · exact hfinite

/-- Finite list energy is invariant under a voter relabeling. -/
theorem finiteListEnergy_relabelVoters {K : ℕ}
    (eV : W ≃ V) (σ : Profile V C)
    (hchar : BiasedMetric.CharacterizationAt σ)
    (hchar' : BiasedMetric.CharacterizationAt (Profile.relabelVoters eV σ))
    (hK : 0 < K)
    (hfinite : ∃ L : KList K C, BiasedMetric.listLambda σ L hK ≠ ⊤) :
    ∃ L : KList K C,
      BiasedMetric.listLambda (Profile.relabelVoters eV σ) L hK ≠ ⊤ := by
  obtain ⟨L, hL⟩ := hfinite
  refine ⟨L, ?_⟩
  rw [BiasedMetric.listLambda_relabelVoters_of_characterization
    eV σ hchar hchar' L hK]
  exact hL

/-- `rem:gibbs-basic-properties`, neutrality.  Candidate relabeling pushes the
entire output lottery forward; voter relabeling is allowed simultaneously. -/
theorem gibbsRule_neutral {K : ℕ}
    (eV : W ≃ V) (eC : C ≃ D) (σ : Profile V C)
    (η : ℝ) (hK : 0 < K)
    (hfinite : ∃ L : KList K C, BiasedMetric.listLambda σ L hK ≠ ⊤) :
    Gibbs.listCandidateLottery η
        (fun L ↦ BiasedMetric.listLambda (Profile.relabel eV eC σ) L hK)
        (finiteListEnergy_relabel eV eC σ
          (BiasedMetric.characterizationAt σ)
          (BiasedMetric.characterizationAt (Profile.relabel eV eC σ))
          hK hfinite) hK =
      (Gibbs.listCandidateLottery η
        (fun L ↦ BiasedMetric.listLambda σ L hK) hfinite hK).map eC := by
  apply Gibbs.inducedLottery_equiv (KList.relabelEquiv eC) eC η
    (fun L ↦ BiasedMetric.listLambda σ L hK)
    (fun L ↦ BiasedMetric.listLambda (Profile.relabel eV eC σ) L hK)
    (fun L ↦ BiasedMetric.listLambda_relabel_of_characterization
      eV eC σ (BiasedMetric.characterizationAt σ)
        (BiasedMetric.characterizationAt (Profile.relabel eV eC σ)) L hK)
    hfinite (finiteListEnergy_relabel eV eC σ
      (BiasedMetric.characterizationAt σ)
      (BiasedMetric.characterizationAt (Profile.relabel eV eC σ))
      hK hfinite)
    (fun L ↦ L.toLottery hK) (fun L ↦ L.toLottery hK)
  intro L
  exact KList.toLottery_relabel eC L hK

/-- `rem:gibbs-basic-properties`, anonymity.  Relabeling voters leaves the
candidate lottery unchanged. -/
theorem gibbsRule_anonymous {K : ℕ}
    (eV : W ≃ V) (σ : Profile V C)
    (η : ℝ) (hK : 0 < K)
    (hfinite : ∃ L : KList K C, BiasedMetric.listLambda σ L hK ≠ ⊤) :
    Gibbs.listCandidateLottery η
        (fun L ↦ BiasedMetric.listLambda (Profile.relabelVoters eV σ) L hK)
        (finiteListEnergy_relabelVoters eV σ
          (BiasedMetric.characterizationAt σ)
          (BiasedMetric.characterizationAt (Profile.relabelVoters eV σ))
          hK hfinite) hK =
      Gibbs.listCandidateLottery η
        (fun L ↦ BiasedMetric.listLambda σ L hK) hfinite hK := by
  have h := Gibbs.inducedLottery_equiv (Equiv.refl (KList K C)) (Equiv.refl C) η
    (fun L ↦ BiasedMetric.listLambda σ L hK)
    (fun L ↦ BiasedMetric.listLambda (Profile.relabelVoters eV σ) L hK)
    (fun L ↦ BiasedMetric.listLambda_relabelVoters_of_characterization
      eV σ (BiasedMetric.characterizationAt σ)
        (BiasedMetric.characterizationAt (Profile.relabelVoters eV σ)) L hK)
    hfinite (finiteListEnergy_relabelVoters eV σ
      (BiasedMetric.characterizationAt σ)
      (BiasedMetric.characterizationAt (Profile.relabelVoters eV σ))
      hK hfinite)
    (fun L ↦ L.toLottery hK) (fun L ↦ L.toLottery hK)
    (fun L ↦ by
      change L.toLottery hK = (L.toLottery hK).map (Equiv.refl C)
      exact (Lottery.map_refl (L.toLottery hK)).symm)
  simpa only [Gibbs.listCandidateLottery, Lottery.map_refl] using h

end ListRule

end

end MetricVoting



-- Prove2me | Definitions.hex_51.hex_26.Def_MetricVoting_Gibbs_Rule
-- name    : MetricVoting_Gibbs_Rule
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:33:49.212614+00:00
-- url     : https://prove2.me/theorems/51263c89-8046-5271-8885-6056d3c283b1
-- title:
--   Candidate lotteries induced by finite state distributions
-- statement:
--   The manuscript first samples a list state and then samples a candidate from
--   the list lottery.  This file defines that finite mixture as `PMF.bind` and
--   proves the real finite-sum identities used by the distortion and sensitivity
--   arguments.

import Mathlib.Probability.ProbabilityMassFunction.Monad
import Definitions.hex_85.hex_2b.Def_MetricVoting_Gibbs_Real
import Definitions.hex_a7.hex_ba.Def_MetricVoting_SocialChoice_Metric

/-!
# Candidate lotteries induced by finite state distributions

The manuscript first samples a list state and then samples a candidate from
the list lottery.  This file defines that finite mixture as `PMF.bind` and
proves the real finite-sum identities used by the distortion and sensitivity
arguments.
-/

set_option autoImplicit false

namespace MetricVoting

open scoped BigOperators ENNReal

noncomputable section

universe u v w

namespace Lottery

variable {Ω : Type u} {C : Type v}

/-- Mix a finite family of lotteries according to a state distribution. -/
def kernelMixture (π : Lottery Ω) (p : Ω → Lottery C) : Lottery C :=
  π.bind p

@[simp]
theorem kernelMixture_apply [Fintype Ω]
    (π : Lottery Ω) (p : Ω → Lottery C) (c : C) :
    kernelMixture π p c = ∑ ω : Ω, π ω * p ω c := by
  rw [kernelMixture, PMF.bind_apply, tsum_fintype]

/-- Point masses of a finite kernel mixture are the corresponding finite
mixture of real point masses. -/
theorem realMass_kernelMixture [Fintype Ω]
    (π : Lottery Ω) (p : Ω → Lottery C) (c : C) :
    realMass (kernelMixture π p) c =
      ∑ ω : Ω, realMass π ω * realMass (p ω) c := by
  rw [realMass, kernelMixture_apply]
  rw [ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro ω _
    simp [realMass, ENNReal.toReal_mul]
  · intro ω _
    exact ENNReal.mul_ne_top (π.apply_ne_top ω) ((p ω).apply_ne_top c)

/-- Finite expectation commutes with a finite lottery mixture. -/
theorem expectation_kernelMixture [Fintype Ω] [Fintype C]
    (π : Lottery Ω) (p : Ω → Lottery C) (f : C → ℝ) :
    expectation (kernelMixture π p) f =
      expectation π (fun ω ↦ expectation (p ω) f) := by
  simp only [expectation, realMass_kernelMixture]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

end Lottery

namespace Gibbs

variable {Ω : Type u} {C : Type v}

/-- The output lottery obtained by drawing a finite Gibbs state and then
drawing from the state's candidate lottery. -/
def inducedLottery [Fintype Ω]
    (η : ℝ) (E : Ω → ENNReal) (hfinite : ∃ ω, E ω ≠ ⊤)
    (p : Ω → Lottery C) : Lottery C :=
  Lottery.kernelMixture (distribution η E hfinite) p

theorem inducedLottery_realMass [Fintype Ω]
    (η : ℝ) (E : Ω → ENNReal) (hfinite : ∃ ω, E ω ≠ ⊤)
    (p : Ω → Lottery C) (c : C) :
    Lottery.realMass (inducedLottery η E hfinite p) c =
      ∑ ω : Ω, probability η E hfinite ω * Lottery.realMass (p ω) c := by
  exact Lottery.realMass_kernelMixture (distribution η E hfinite) p c

theorem inducedLottery_expectation [Fintype Ω] [Fintype C]
    (η : ℝ) (E : Ω → ENNReal) (hfinite : ∃ ω, E ω ≠ ⊤)
    (p : Ω → Lottery C) (f : C → ℝ) :
    Lottery.expectation (inducedLottery η E hfinite p) f =
      ∑ ω : Ω, probability η E hfinite ω *
        Lottery.expectation (p ω) f := by
  rw [inducedLottery, Lottery.expectation_kernelMixture]
  rfl

end Gibbs

namespace KList

variable {K : ℕ} {C : Type v}

/-- The candidate lottery obtained by sampling a list according to `π` and
then sampling an entry uniformly from that list. -/
def mixtureLottery (π : Lottery (KList K C)) (hK : 0 < K) : Lottery C :=
  Lottery.kernelMixture π (fun L ↦ L.toLottery hK)

theorem mixtureLottery_realMass [Fintype C]
    (π : Lottery (KList K C)) (hK : 0 < K) (c : C) :
    Lottery.realMass (mixtureLottery π hK) c =
      ∑ L : KList K C,
        Lottery.realMass π L * Lottery.realMass (L.toLottery hK) c := by
  exact Lottery.realMass_kernelMixture π (fun L ↦ L.toLottery hK) c

theorem lotterySocialCost_mixtureLottery
    {V : Type w} {σ : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C]
    (d : ConsistentPseudoMetric σ) (π : Lottery (KList K C)) (hK : 0 < K) :
    lotterySocialCost d (mixtureLottery π hK) =
      ∑ L : KList K C,
        Lottery.realMass π L * lotterySocialCost d (L.toLottery hK) := by
  rw [lotterySocialCost, mixtureLottery, Lottery.expectation_kernelMixture]
  rfl

end KList

namespace Gibbs

variable {K : ℕ} {C : Type v}

/-- The manuscript's two-stage Gibbs rule on ordered `K`-lists. -/
def listCandidateLottery [Fintype C]
    (η : ℝ) (E : KList K C → ENNReal)
    (hfinite : ∃ L, E L ≠ ⊤) (hK : 0 < K) : Lottery C :=
  inducedLottery η E hfinite (fun L ↦ L.toLottery hK)

theorem listCandidateLottery_eq_mixture [Fintype C]
    (η : ℝ) (E : KList K C → ENNReal)
    (hfinite : ∃ L, E L ≠ ⊤) (hK : 0 < K) :
    listCandidateLottery η E hfinite hK =
      KList.mixtureLottery (distribution η E hfinite) hK :=
  rfl

theorem lotterySocialCost_listCandidateLottery
    {V : Type w} {σ : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C]
    (d : ConsistentPseudoMetric σ)
    (η : ℝ) (E : KList K C → ENNReal)
    (hfinite : ∃ L, E L ≠ ⊤) (hK : 0 < K) :
    lotterySocialCost d (listCandidateLottery η E hfinite hK) =
      ∑ L : KList K C, probability η E hfinite L *
        lotterySocialCost d (L.toLottery hK) := by
  rw [listCandidateLottery, inducedLottery, lotterySocialCost,
    Lottery.expectation_kernelMixture]
  rfl

end Gibbs

end

end MetricVoting



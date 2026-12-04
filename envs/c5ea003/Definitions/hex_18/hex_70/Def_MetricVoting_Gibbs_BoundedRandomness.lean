-- Prove2me | Definitions.hex_18.hex_70.Def_MetricVoting_Gibbs_BoundedRandomness
-- name    : MetricVoting_Gibbs_BoundedRandomness
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:10:47.967255+00:00
-- url     : https://prove2.me/theorems/1870a8eb-a379-54b6-ad8b-a6a5a74f64f3
-- title:
--   Bounded randomness gives uniformly good lists
-- statement:
--   This module isolates the cited bounded-randomness input used in the first
--   formalization stage.  The input is a theorem argument, not a project axiom.
--   Together with the biased-metric characterization, its distortion guarantee
--   implies the finite list-energy bound required by the manuscript Gibbs rule.

import Definitions.hex_a3.hex_94.Def_MetricVoting_Gibbs_Family

/-!
# Bounded randomness gives uniformly good lists

This module isolates the cited bounded-randomness input used in the first
formalization stage.  The input is a theorem argument, not a project axiom.
Together with the biased-metric characterization, its distortion guarantee
implies the finite list-energy bound required by the manuscript Gibbs rule.
-/

set_option autoImplicit false

namespace MetricVoting.Gibbs

open scoped ENNReal

noncomputable section

universe u v

/-- The exact bounded-randomness input needed by `prop:br-uniform-list`,
uniformly over finite nonempty voter types in one universe and for a fixed
candidate type. -/
def UniformBoundedRandomnessHypothesis
    (C : Type v) (K : ℕ) (hK : 0 < K) (ε : ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] [Nonempty V] [Fintype C] [Nonempty C],
    ∀ σ : Profile V C, ∃ L : KList K C,
      profileDistortion σ (L.toLottery hK) ≤ ENNReal.ofReal (3 - ε)

/-- At one profile, a `(3 - ε)` list-distortion witness has finite biased
metric energy at most `1 - ε / 2`, assuming the exact characterization.

The upper endpoint `ε ≤ 2` is used only to keep `3 - ε` nonnegative when
passing between `ENNReal` and `Real`.
-/
theorem goodListAt_of_boundedRandomness
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (σ : Profile V C) (K : ℕ) (hK : 0 < K) (ε : ℝ)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 2)
    (hchar : BiasedMetric.CharacterizationAt σ)
    (hbr : ∃ L : KList K C,
      profileDistortion σ (L.toLottery hK) ≤ ENNReal.ofReal (3 - ε)) :
    GoodListAt σ K hK (ε / 2) := by
  rcases hbr with ⟨L, hdist⟩
  let lam : ENNReal := BiasedMetric.listLambda σ L hK
  have hdist' := hdist
  rw [hchar (L.toLottery hK)] at hdist'
  have hsum : (1 + 2 * lam : ENNReal) ≤ ENNReal.ofReal (3 - ε) := by
    simpa [lam, BiasedMetric.listLambda] using hdist'
  have hsumFinite : (1 + 2 * lam : ENNReal) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum
  have hmulFinite : (2 * lam : ENNReal) ≠ ⊤ :=
    (ENNReal.add_ne_top.mp hsumFinite).2
  have hlamFinite : lam ≠ ⊤ := by
    intro htop
    simp [htop] at hmulFinite
  have hright : 0 ≤ 3 - ε := by
    linarith [hε.2]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
  rw [ENNReal.toReal_add (by norm_num) hmulFinite,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hright] at hreal
  norm_num at hreal
  refine ⟨L, ?_, ?_⟩
  · simpa [lam] using hlamFinite
  · change lam.toReal ≤ 1 - ε / 2
    linarith

/-- `prop:br-uniform-list` in its stage-one form: the cited
bounded-randomness theorem and the cited biased-metric characterization are
explicit theorem arguments, and no axiom is introduced. -/
theorem uniformGoodList_of_boundedRandomness
    {C : Type v} (K : ℕ) (hK : 0 < K) (ε : ℝ)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 2)
    (hbr : UniformBoundedRandomnessHypothesis.{u, v} C K hK ε)
    (hchar : UniformCharacterizationHypothesis.{u, v} C) :
    UniformGoodListHypothesis.{u, v} C K hK (ε / 2) := by
  intro V _ _ _ _ σ
  exact goodListAt_of_boundedRandomness σ K hK ε hε (hchar σ) (hbr σ)

end

end MetricVoting.Gibbs



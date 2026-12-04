-- Prove2me | Definitions.hex_18.hex_62.Def_MetricVoting_SocialChoice_Basic
-- name    : MetricVoting_SocialChoice_Basic
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:22:31.01848+00:00
-- url     : https://prove2.me/theorems/1862e9d6-e6c4-57bd-af2a-3479818334e1
-- title:
--   Finite ordinal profiles and rules
-- statement:
--   Preferences are bundled strict linear orders.  Profiles retain the voter type,
--   so deleting a voter changes the domain to the corresponding subtype rather than
--   silently reindexing the remaining voters.

import Definitions.hex_2d.hex_bb.Def_MetricVoting_FiniteProbability

/-!
# Finite ordinal profiles and rules

Preferences are bundled strict linear orders.  Profiles retain the voter type,
so deleting a voter changes the domain to the corresponding subtype rather than
silently reindexing the remaining voters.
-/

set_option autoImplicit false

namespace MetricVoting

open scoped BigOperators ENNReal

universe u v

/-- A strict preference ranking is a bundled linear order. -/
abbrev Preference (C : Type v) := LinearOrder C

namespace Preference

/-- `ranksAbove r a b` means that `a` precedes `b` in the bundled ranking. -/
def ranksAbove {C : Type v} (r : Preference C) (a b : C) : Prop :=
  r.toLT.lt a b

theorem ranksAbove_irrefl {C : Type v} (r : Preference C) (a : C) :
    ¬r.ranksAbove a a := by
  letI : LinearOrder C := r
  exact lt_irrefl a

theorem ranksAbove_trans {C : Type v} (r : Preference C) {a b c : C}
    (hab : r.ranksAbove a b) (hbc : r.ranksAbove b c) : r.ranksAbove a c := by
  letI : LinearOrder C := r
  exact lt_trans hab hbc

theorem ranksAbove_asymm {C : Type v} (r : Preference C) {a b : C}
    (hab : r.ranksAbove a b) : ¬r.ranksAbove b a := by
  letI : LinearOrder C := r
  exact LT.lt.asymm hab

end Preference

/-- A profile assigns a bundled preference ranking to each voter. -/
abbrev Profile (V : Type u) (C : Type v) := V → Preference C

namespace Profile

variable {V : Type u} {C : Type v}

/-- Whether voter `v` ranks candidate `a` above candidate `b`. -/
def RanksAbove (σ : Profile V C) (v : V) (a b : C) : Prop :=
  Preference.ranksAbove (σ v) a b

/-- Delete voter `v`, retaining the remaining voters as the subtype `u ≠ v`. -/
@[reducible]
def delete (σ : Profile V C) (v : V) : Profile {u : V // u ≠ v} C :=
  fun u ↦ σ u.1

@[simp]
theorem delete_apply (σ : Profile V C) (v : V) (u : {u : V // u ≠ v}) :
    delete σ v u = σ u.1 := rfl

@[simp]
theorem ranksAbove_delete (σ : Profile V C) (v : V) (u : {u : V // u ≠ v})
    (a b : C) :
    RanksAbove (delete σ v) u a b ↔ RanksAbove σ u.1 a b :=
  Iff.rfl

/-- Two profiles differ in the ranking of exactly one voter. -/
def ReplacementAdjacent (σ τ : Profile V C) : Prop :=
  ∃ v : V, σ v ≠ τ v ∧ ∀ u : V, u ≠ v → σ u = τ u

theorem replacementAdjacent_symm {σ τ : Profile V C}
    (h : ReplacementAdjacent σ τ) : ReplacementAdjacent τ σ := by
  obtain ⟨v, hv, hsame⟩ := h
  refine ⟨v, hv.symm, ?_⟩
  intro u hu
  exact (hsame u hu).symm

theorem not_replacementAdjacent_self (σ : Profile V C) :
    ¬ReplacementAdjacent σ σ := by
  rintro ⟨v, hv, _hsame⟩
  exact hv rfl

end Profile

/-- An ordered list of `K` candidates; repeated candidates are allowed. -/
abbrev KList (K : ℕ) (C : Type v) := Fin K → C

namespace KList

noncomputable section

variable {K : ℕ} {C : Type v}

/-- The lottery obtained by uniformly sampling an entry of a nonempty list. -/
def toLottery (L : KList K C) (hK : 0 < K) : Lottery C := by
  letI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  exact PMF.map L (PMF.uniformOfFintype (Fin K))

theorem toLottery_apply (L : KList K C) (hK : 0 < K) (c : C) :
    toLottery L hK c =
      ∑ j : Fin K,
        {j : Fin K | c = L j}.indicator
          (fun _ ↦ (Fintype.card (Fin K) : ENNReal)⁻¹) j := by
  classical
  simp [toLottery, PMF.map_apply, Set.indicator_apply]

/-- Every candidate occurring in a nonempty `K`-list receives probability at
least `1 / K` in its induced lottery. -/
theorem one_div_card_le_realMass_toLottery_of_eq
    (L : KList K C) (hK : 0 < K) (j : Fin K) (c : C) (hj : L j = c) :
    1 / (K : ℝ) ≤ Lottery.realMass (toLottery L hK) c := by
  classical
  have hmass : (Fintype.card (Fin K) : ENNReal)⁻¹ ≤ toLottery L hK c := by
    rw [toLottery_apply]
    calc
      (Fintype.card (Fin K) : ENNReal)⁻¹ =
          {i : Fin K | c = L i}.indicator
            (fun _ ↦ (Fintype.card (Fin K) : ENNReal)⁻¹) j := by
        simp [hj]
      _ ≤ ∑ i : Fin K,
          {i : Fin K | c = L i}.indicator
            (fun _ ↦ (Fintype.card (Fin K) : ENNReal)⁻¹) i := by
        exact Finset.single_le_sum (fun i _hi ↦ bot_le) (Finset.mem_univ j)
  have hreal := ENNReal.toReal_mono ((toLottery L hK).apply_ne_top c) hmass
  simpa [Lottery.realMass, one_div] using hreal

/-- Support form of `one_div_card_le_realMass_toLottery_of_eq`. -/
theorem one_div_card_le_realMass_toLottery_of_mem_support
    (L : KList K C) (hK : 0 < K) (c : C)
    (hc : c ∈ (toLottery L hK).support) :
    1 / (K : ℝ) ≤ Lottery.realMass (toLottery L hK) c := by
  have hexists : ∃ j : Fin K, L j = c := by
    simpa [toLottery] using hc
  obtain ⟨j, hj⟩ := hexists
  exact one_div_card_le_realMass_toLottery_of_eq L hK j c hj

end

end KList

/-- A randomized voting rule for fixed voter and candidate types. -/
abbrev VotingRule (V : Type u) (C : Type v) := Profile V C → Lottery C

/--
A rule family that can be evaluated on any finite nonempty voter type in a fixed
universe, while retaining a common finite nonempty candidate type.
-/
structure RuleFamily (C : Type v) where
  outcome :
    {V : Type u} → [Fintype V] → [Nonempty V] →
      [Fintype C] → [Nonempty C] → Profile V C → Lottery C

namespace RuleFamily

variable {C : Type v}

/-- Restrict a rule family to a fixed voter type. -/
def fixed (F : RuleFamily C) {V : Type u}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C] : VotingRule V C :=
  F.outcome

end RuleFamily

end MetricVoting



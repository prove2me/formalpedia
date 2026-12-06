-- Prove2me | Definitions.hex_df.hex_b9.Def_Tile_Assembly_Omega_r3
-- name    : Tile_Assembly_Omega_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T17:06:37.518442+00:00
-- url     : https://prove2.me/theorems/dfb9e6e2-bb62-4b2f-9a9c-8c2fa48163f4
-- title:
--   Tile.Assembly.Omega
-- statement:
--   Module `Tile.Assembly.Omega` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/Assembly/Omega.lean

import Definitions.hex_9e.hex_66.Def_Tile_Assembly_Configuration
import Definitions.hex_01.hex_2d.Def_Tile_Geometry_Reachability_r3
import Mathlib.Data.Set.Finite.Basic

/-!
# Pointwise limits of irreversible configuration chains

An arbitrary transition system has no canonical omega result.  This module
isolates the additional semantic fact used by irreversible tile models: every
stage extends the preceding partial configuration.  The pointwise union is
then functional, is the least common extension, and is captured on every
finite observation region at some finite stage.
-/

namespace Tile
namespace Configuration

/-- A `Nat`-indexed chain of immutable partial configurations. -/
structure OmegaChain (location payload : Type*) where
  state : Nat → Configuration location payload
  mono_succ : ∀ n, IsSubconfiguration (state n) (state (n + 1))

namespace OmegaChain

variable {location payload : Type*}

/-- Earlier stages extend into all later stages. -/
theorem mono (chain : OmegaChain location payload) {m n : Nat} (h : m ≤ n) :
    IsSubconfiguration (chain.state m) (chain.state n) := by
  exact Nat.le_induction (isSubconfiguration_refl (chain.state m))
    (fun k _ ih => ih.trans (chain.mono_succ k)) n h

/-- Any two stages agree wherever both are defined. -/
theorem compatible (chain : OmegaChain location payload) (m n : Nat) :
    Compatible (chain.state m) (chain.state n) := by
  apply (compatible_iff_exists_commonExtension _ _).mpr
  refine ⟨chain.state (max m n), chain.mono (Nat.le_max_left m n), ?_⟩
  exact chain.mono (Nat.le_max_right m n)

/-- The first occupied stage at each cell supplies the pointwise union value.
The minimum is used only to make the definition deterministic; all occupied
stages carry the same value by chain compatibility. -/
noncomputable def limit (chain : OmegaChain location payload) :
    Configuration location payload := by
  classical
  exact fun p =>
    if h : ∃ n, chain.state n p ≠ none then
      chain.state (Nat.find h) p
    else
      none

/-- Every stage embeds into the pointwise limit. -/
theorem stage_le_limit (chain : OmegaChain location payload) (n : Nat) :
    IsSubconfiguration (chain.state n) chain.limit := by
  classical
  intro p value hvalue
  have hexists : ∃ k, chain.state k p ≠ none :=
    ⟨n, by simp [hvalue]⟩
  rw [limit, dif_pos hexists]
  have hfirst : chain.state (Nat.find hexists) p ≠ none :=
    Nat.find_spec hexists
  have hle : Nat.find hexists ≤ n :=
    Nat.find_min' hexists (by simp [hvalue])
  cases hfirstValue : chain.state (Nat.find hexists) p with
  | none => exact (hfirst hfirstValue).elim
  | some firstValue =>
      have hatN : chain.state n p = some firstValue :=
        chain.mono hle p firstValue hfirstValue
      have heq : firstValue = value := value_unique hatN hvalue
      simp [heq]

/-- A limit value is present exactly when it occurs at a finite stage. -/
theorem limit_eq_some_iff (chain : OmegaChain location payload)
    (p : location) (value : payload) :
    chain.limit p = some value ↔
      ∃ n, chain.state n p = some value := by
  constructor
  · intro hlimit
    classical
    unfold limit at hlimit
    split at hlimit
    next hexists => exact ⟨Nat.find hexists, hlimit⟩
    next => contradiction
  · rintro ⟨n, hvalue⟩
    exact chain.stage_le_limit n p value hvalue

/-- The limit is the least common extension of all stages. -/
theorem limit_least (chain : OmegaChain location payload)
    {upper : Configuration location payload}
    (hupper : ∀ n, IsSubconfiguration (chain.state n) upper) :
    IsSubconfiguration chain.limit upper := by
  intro p value hvalue
  rcases (chain.limit_eq_some_iff p value).mp hvalue with ⟨n, hn⟩
  exact hupper n p value hn

/-- Occupied support of the limit is the union of the stage supports. -/
theorem support_limit (chain : OmegaChain location payload) :
    chain.limit.support = ⋃ n, (chain.state n).support := by
  ext p
  constructor
  · intro hp
    cases hlimit : chain.limit p with
    | none => exact (hp hlimit).elim
    | some value =>
        rcases (chain.limit_eq_some_iff p value).mp hlimit with ⟨n, hn⟩
        rw [Set.mem_iUnion]
        exact ⟨n, by simp [support, hn]⟩
  · intro hp
    rw [Set.mem_iUnion] at hp
    rcases hp with ⟨n, hn⟩
    cases hstage : chain.state n p with
    | none => exact (hn hstage).elim
    | some value =>
        have hlimit := chain.stage_le_limit n p value hstage
        simp [support, hlimit]

/-- Each single cell has stabilized by some finite stage.  Empty limit cells
are empty at every stage; occupied limit cells stabilize from their first
appearance onward. -/
theorem eventually_eq_limit (chain : OmegaChain location payload)
    (p : location) :
    ∃ N, ∀ n, N ≤ n → chain.state n p = chain.limit p := by
  cases hlimit : chain.limit p with
  | none =>
      refine ⟨0, ?_⟩
      intro n _
      cases hstage : chain.state n p with
      | none => rfl
      | some value =>
          have := chain.stage_le_limit n p value hstage
          rw [hlimit] at this
          contradiction
  | some value =>
      rcases (chain.limit_eq_some_iff p value).mp hlimit with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      intro n hNn
      have hvalue : chain.state n p = some value :=
        chain.mono hNn p value hN
      exact hvalue

/-- Every finite observation region agrees exactly with the omega limit after
one common finite stage. -/
theorem finite_eventually_eq_limit (chain : OmegaChain location payload)
    (region : Finset location) :
    ∃ N, ∀ n, N ≤ n → ∀ p ∈ region,
      chain.state n p = chain.limit p := by
  classical
  induction region using Finset.induction_on with
  | empty =>
      exact ⟨0, by simp⟩
  | @insert p region hp ih =>
      rcases ih with ⟨N, hN⟩
      rcases chain.eventually_eq_limit p with ⟨P, hP⟩
      refine ⟨max N P, ?_⟩
      intro n hn q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hP n ((Nat.le_max_right N P).trans hn)
      · exact hN n ((Nat.le_max_left N P).trans hn) q hq

/-- If an immutable omega union has finite support, then the entire
configuration—not merely each fixed finite observation—has stabilized at one
finite stage. -/
theorem eventually_eq_limit_of_finite_support
    (chain : OmegaChain location payload)
    (hfinite : chain.limit.support.Finite) :
    ∃ N, ∀ n, N ≤ n → chain.state n = chain.limit := by
  classical
  let region : Finset location := hfinite.toFinset
  rcases chain.finite_eventually_eq_limit region with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  funext p
  cases hlimit : chain.limit p with
  | none =>
      cases hstage : chain.state n p with
      | none => rfl
      | some value =>
          have hpersist := chain.stage_le_limit n p value hstage
          rw [hlimit] at hpersist
          contradiction
  | some value =>
      have hp : p ∈ region := by
        change p ∈ hfinite.toFinset
        rw [hfinite.mem_toFinset]
        change chain.limit p ≠ none
        simp [hlimit]
      simpa [hlimit] using hN n hn p hp

/-- Nonemptiness of any stage, in particular the seed stage, persists to the
limit. -/
theorem limit_support_nonempty (chain : OmegaChain location payload)
    {n : ℕ} (h : (chain.state n).support.Nonempty) :
    chain.limit.support.Nonempty :=
  h.mono (chain.stage_le_limit n).support_mono

/-- Connectivity in a fixed relation is preserved by a monotone omega union.
Two limit vertices occur together at a finite common stage, whose finite path
then embeds into the limit support. -/
theorem connectedWithin_limit (chain : OmegaChain location payload)
    {relation : location → location → Prop}
    (hconnected : ∀ n,
      Geometry.ConnectedWithin relation (chain.state n).support) :
    Geometry.ConnectedWithin relation chain.limit.support := by
  intro p hp q hq
  rw [chain.support_limit, Set.mem_iUnion] at hp hq
  rcases hp with ⟨m, hm⟩
  rcases hq with ⟨n, hn⟩
  let k := max m n
  have hmk : m ≤ k := Nat.le_max_left m n
  have hnk : n ≤ k := Nat.le_max_right m n
  have hpAtK : p ∈ (chain.state k).support :=
    (chain.mono hmk).support_mono hm
  have hqAtK : q ∈ (chain.state k).support :=
    (chain.mono hnk).support_mono hn
  have hpath := hconnected k hpAtK hqAtK
  apply Relation.ReflTransGen.mono _ hpath
  intro x y hxy
  exact ⟨(chain.stage_le_limit k).support_mono hxy.1,
    (chain.stage_le_limit k).support_mono hxy.2.1, hxy.2.2⟩

end OmegaChain
end Configuration
end Tile



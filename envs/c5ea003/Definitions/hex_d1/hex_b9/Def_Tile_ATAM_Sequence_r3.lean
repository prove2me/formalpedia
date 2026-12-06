-- Prove2me | Definitions.hex_d1.hex_b9.Def_Tile_ATAM_Sequence_r3
-- name    : Tile_ATAM_Sequence_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T17:07:31.832384+00:00
-- url     : https://prove2.me/theorems/d1b986bb-d8e5-45f1-a121-574771b09778
-- title:
--   Tile.ATAM.Sequence
-- statement:
--   Module `Tile.ATAM.Sequence` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/ATAM/Sequence.lean

import Definitions.hex_df.hex_b9.Def_Tile_Assembly_Omega_r3
import Definitions.hex_d7.hex_6e.Def_Tile_ATAM_Ancestry_r3

/-!
# Finite and omega aTAM assembly sequences

The source paper allows both finite and `Nat`-indexed assembly sequences.  A
generic dynamics supplies only the trajectory; standard aTAM one-tile growth
additionally supplies immutable subconfiguration monotonicity, so its omega
result is the pointwise union developed in `Tile.Assembly.Omega`.
-/

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A `Nat`-indexed standard aTAM trajectory from a specified legal state. -/
abbrev OmegaSequence (S : System d Label) (initial : S.State) :=
  S.dynamics.OmegaRun initial

namespace OmegaSequence

/-- Forget stability and inventory evidence, retaining the irreversible chain
of raw configurations. -/
def toOmegaChain (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) :
    Configuration.OmegaChain (Geometry.Position d)
      (TileType d (GluePort Label)) where
  state n := (run.state n).1
  mono_succ n := (run.step n).isSubconfiguration S

/-- Pointwise-union result of an omega aTAM sequence. -/
noncomputable def limitRaw (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) : RawAssembly d (GluePort Label) :=
  (run.toOmegaChain S).limit

/-- Every finite stage is a subconfiguration of the omega result. -/
theorem stage_le_limitRaw (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) (n : Nat) :
    Configuration.IsSubconfiguration (run.state n).1 (run.limitRaw S) :=
  (run.toOmegaChain S).stage_le_limit n

/-- A tile occurs in the omega result exactly when it occurs at a finite
stage.  This is finite birth, not a fairness assertion. -/
theorem limitRaw_eq_some_iff (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) (p : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    run.limitRaw S p = some tile ↔
      ∃ n, (run.state n).1 p = some tile :=
  (run.toOmegaChain S).limit_eq_some_iff p tile

/-- Every fixed finite set of cells stabilizes exactly to its limit pattern at
one common finite stage. -/
theorem finite_eventually_eq_limitRaw (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (region : Finset (Geometry.Position d)) :
    ∃ N, ∀ n, N ≤ n → ∀ p ∈ region,
      (run.state n).1 p = run.limitRaw S p :=
  (run.toOmegaChain S).finite_eventually_eq_limit region

/-- The pointwise union still uses only tile types from the finite inventory. -/
theorem limitRaw_usesOnly (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) :
    UsesOnly S.tileSet (run.limitRaw S) := by
  intro p tile htile
  rcases (run.limitRaw_eq_some_iff S p tile).mp htile with ⟨n, hn⟩
  exact (run.state n).2.1 p tile hn

/-- The pointwise union of legal assembly stages remains a nonempty connected
assembly. -/
theorem limitRaw_isAssembly (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) :
    IsAssembly (run.limitRaw S) := by
  constructor
  · exact (run.toOmegaChain S).limit_support_nonempty
      (run.state 0).2.2.1.nonempty
  · exact (run.toOmegaChain S).connectedWithin_limit
      (fun n => (run.state n).2.2.1.connected)

/-- Stability passes to an omega union.  A nontrivial limit cut has two
finite-born witnesses; at a common stage its finite cut certificate exists and
then transports unchanged into the limit. -/
theorem limitRaw_stable (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) :
    Stable S.temperature S.glue.interactionLaw (run.limitRaw S) := by
  intro side hcut
  rcases hcut with ⟨⟨p, hp, hpSide⟩, ⟨q, hq, hqSide⟩⟩
  change p ∈ (run.toOmegaChain S).limit.support at hp
  change q ∈ (run.toOmegaChain S).limit.support at hq
  rw [(run.toOmegaChain S).support_limit, Set.mem_iUnion] at hp hq
  rcases hp with ⟨m, hm⟩
  rcases hq with ⟨n, hn⟩
  let k := max m n
  have hpAtK : p ∈ (run.state k).1.support :=
    ((run.toOmegaChain S).mono (Nat.le_max_left m n)).support_mono hm
  have hqAtK : q ∈ (run.state k).1.support :=
    ((run.toOmegaChain S).mono (Nat.le_max_right m n)).support_mono hn
  have hstageCut : NontrivialCut (run.state k).1 side :=
    ⟨⟨p, hpAtK, hpSide⟩, ⟨q, hqAtK, hqSide⟩⟩
  exact ((run.state k).2.2.2 side hstageCut).mono
    (run.stage_le_limitRaw S k)

/-- Package the omega result as a legal system state. -/
noncomputable def limitState (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) : S.State :=
  ⟨run.limitRaw S, run.limitRaw_usesOnly S,
    run.limitRaw_isAssembly S, run.limitRaw_stable S⟩

@[simp]
theorem limitState_val (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) :
    (run.limitState S).1 = run.limitRaw S := rfl

/-- A finite-support omega result has already appeared exactly at one finite
stage, and all later stages are equal to it. -/
theorem finite_result_stabilizes (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial)
    (hfinite : (run.limitState S).1.support.Finite) :
    ∃ N, ∀ n, N ≤ n → run.state n = run.limitState S := by
  have hrawFinite : (run.limitRaw S).support.Finite := hfinite
  rcases (run.toOmegaChain S).eventually_eq_limit_of_finite_support
      hrawFinite with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  apply Subtype.ext
  exact hN n hn

end OmegaSequence

/-- Production by a genuine infinite assembly sequence and its pointwise
union result. -/
def OmegaProduces (S : System d Label) (before after : S.State) : Prop :=
  ∃ run : S.OmegaSequence before, run.limitState S = after

/-- The paper-facing production relation: either a finite reflexive-transitive
history or the result of a `Nat`-indexed omega assembly sequence. -/
def Produces (S : System d Label) (before after : S.State) : Prop :=
  S.FiniteProduces before after ∨ S.OmegaProduces before after

theorem FiniteProduces.toProduces (S : System d Label) {before after : S.State}
    (h : S.FiniteProduces before after) : S.Produces before after :=
  Or.inl h

theorem OmegaProduces.toProduces (S : System d Label) {before after : S.State}
    (h : S.OmegaProduces before after) : S.Produces before after :=
  Or.inr h

/-- An omega production with finite-support result is in fact witnessed by a
finite prefix. -/
theorem OmegaProduces.toFiniteProduces_of_finite_result
    (S : System d Label) {before after : S.State}
    (h : S.OmegaProduces before after)
    (hfinite : after.1.support.Finite) :
    S.FiniteProduces before after := by
  rcases h with ⟨run, hresult⟩
  subst after
  rcases run.finite_result_stabilizes S hfinite with ⟨N, hN⟩
  change S.dynamics.FiniteProduces before (run.limitState S)
  rw [← hN N (Nat.le_refl N)]
  exact run.finiteProduces_state N

/-- Named K9 finite-capture form: a finite omega result is equal to all stages
after one finite index. -/
theorem finite_omega_result_stabilizes
    (S : System d Label) {before after : S.State}
    (h : S.OmegaProduces before after)
    (hfinite : after.1.support.Finite) :
    ∃ run : S.OmegaSequence before, run.limitState S = after ∧
      ∃ N, ∀ n, N ≤ n → run.state n = after := by
  rcases h with ⟨run, hresult⟩
  refine ⟨run, hresult, ?_⟩
  subst after
  exact run.finite_result_stabilizes S hfinite

/-- Every broad production ending in finite support admits a finite history. -/
theorem Produces.toFiniteProduces_of_finite_result
    (S : System d Label) {before after : S.State}
    (h : S.Produces before after)
    (hfinite : after.1.support.Finite) :
    S.FiniteProduces before after := by
  rcases h with hfiniteProduce | homega
  · exact hfiniteProduce
  · exact homega.toFiniteProduces_of_finite_result S hfinite

theorem seed_produces_self (S : System d Label) :
    S.Produces S.seedState S.seedState :=
  (S.seed_finitelyProduces_self).toProduces S

/-- Temperature-one seed reachability also holds for omega-produced results.
For a limit tile, choose a finite birth stage, use the finite-prefix ancestry
theorem there, and transport that old path into the union. -/
theorem Produces.seedBondReachable (S : System d Label)
    (htemperature : S.TemperatureOne) {after : S.State}
    (hproduces : S.Produces S.seedState after) :
    S.SeedBondReachable after.1 := by
  rcases hproduces with hfinite | homega
  · exact hfinite.seedBondReachable S htemperature
  · rcases homega with ⟨run, hresult⟩
    subst after
    intro p hp
    cases hlimit : run.limitRaw S p with
    | none => exact (hp hlimit).elim
    | some tile =>
        rcases (run.limitRaw_eq_some_iff S p tile).mp hlimit with ⟨n, hn⟩
        have hprefix : S.FiniteProduces S.seedState (run.state n) := by
          change S.dynamics.FiniteProduces S.seedState (run.state n)
          exact run.finiteProduces_state n
        have hpStage : p ∈ (run.state n).1.support := by
          simp [Configuration.support, hn]
        rcases (hprefix.seedBondReachable S htemperature) hpStage with
          ⟨root, hroot, hpath⟩
        have hsub := run.stage_le_limitRaw S n
        exact ⟨root, hroot,
          Relation.ReflTransGen.mono
            (restrictedBonded_mono
              (law := S.glue.interactionLaw) hsub)
            hpath⟩

/-- Paper-facing simple-path consequence for both finite and omega
temperature-one production. -/
theorem Produces.seedBondPath (S : System d Label)
    (htemperature : S.TemperatureOne) {after : S.State}
    (hproduces : S.Produces S.seedState after) :
    S.SeedBondPath after.1 :=
  (hproduces.seedBondReachable S htemperature).seedBondPath S

end System
end ATAM
end Tile



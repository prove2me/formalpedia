-- Prove2me | solution 1 for MW17.lemma_5_10
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-13T15:39:05.054382+00:00
-- url     : https://prove2.me/submissions/881a81d7-367f-4210-a3e2-960baa5a4db2

import Theorems.hex_f5.hex_4d.Thm_MW17_stage2_A
import Theorems.hex_b2.hex_c8.Thm_MW17_stage2_fullvis
import Definitions.hex_e1.hex_e8.Def_MW17_defs

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MW17

/-- MW17 Lemma 5.10 (live form), from the Proved nodes `stage2_A` (equivalent productions give the
zone, seed-cage and terminal-top fields) and `stage2_fullvis` (the same conclusion with one more
conjunct, `Visible (P_{0..k} D) k`, which is dropped). -/
theorem solution.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (P : List (PTile Label)) (hP : HSuccessful S m P)
    (s : Side) (hvis : VisibleOnEllIn S m P s)
    (i j : ℕ) (hij : Lemma58Pair S m P s i j) :
    (∃ Q : List (PTile Label), GrowsFrom S S.seedState Q ∧
        ∃ a ∈ Q, a.1 ∉ simulationZone m N) ∨
    ∃ k, (k = i ∨ k = j) ∧ ∃ D : List (PTile Label),
      EnclosingBranch S m P k D ∧
      NowhereHSuccessful m (P.take (k + 1) ++ D.dropLast) ∧
      SameVisibleGlueOnEll S m (P.take (k + 1) ++ D.dropLast) P ∧
      (∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
        HSuccessful S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) →
        TurnsFrom S s (P.take (k + 1) ++ D.take (a + 1) ++ Rp) (P.take (k + 1) ++ D) →
        ¬ Visible (P.take (k + 1) ++ D.take (a + 1) ++ Rp) k ∨
          LowerVisibleGlueOnEll S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) P) := by
  obtain ⟨hZ, hC, hT⟩ := (MW17.stage2_A.{u, v}).1 S htemp N hN m R hEP
  rcases MW17.stage2_fullvis.{v} S htemp N hN m hZ hC hT P hP s hvis i j hij with
    hout | ⟨k, hk, D, h1, h2, h3, h4, -⟩
  · exact Or.inl hout
  · exact Or.inr ⟨k, hk, D, h1, h2, h3, h4⟩

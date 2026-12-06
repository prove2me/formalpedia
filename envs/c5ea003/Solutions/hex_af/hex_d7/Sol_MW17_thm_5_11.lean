-- Prove2me | solution 1 for MW17.thm_5_11
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-13T15:39:06.594314+00:00
-- url     : https://prove2.me/submissions/35042b81-8923-4d45-9430-f68ab8d60be3

import Theorems.hex_f5.hex_4d.Thm_MW17_stage2_A
import Theorems.hex_3d.hex_f5.Thm_MW17_stage2_record
import Theorems.hex_b2.hex_c8.Thm_MW17_stage2_fullvis
import Theorems.hex_0b.hex_f9.Thm_MW17_stage2_T
import Definitions.hex_e1.hex_e8.Def_MW17_defs

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MW17

/-- A value of the word assembly `asm w` is a node of `w` (copy of the unpublished
`Tile.ATAM.Paths.TypedWord.mem_of_asm_eq_some`, proved from the published `place` laws). -/
theorem stage4_mem_of_asm_eq_some {d : ℕ} {PortState : Type*}
    {w : Tile.ATAM.Paths.TypedWord d PortState} {p : Tile.Geometry.Position d}
    {t : Tile.ATAM.TileType d PortState}
    (h : Tile.ATAM.Paths.TypedWord.asm w p = some t) : (p, t) ∈ w := by
  induction w with
  | nil => simp [Tile.ATAM.Paths.TypedWord.asm, Tile.Configuration.empty] at h
  | cons n w ih =>
      have h' : Tile.Configuration.place (Tile.ATAM.Paths.TypedWord.asm w) n.1 n.2 p = some t := h
      by_cases hp : p = n.1
      · subst hp
        rw [Tile.Configuration.place_same] at h'
        cases h'
        exact List.mem_cons_self ..
      · rw [Tile.Configuration.place_of_ne _ _ hp] at h'
        exact List.mem_cons_of_mem _ (ih h')

/-- MW17 Theorem 5.11 (live form), from the Proved nodes `stage2_A` (fields, seed below `h`, Lemma 5.8
windows, seed clearance), `stage2_record` (a visible side `s` of `P`), `stage2_fullvis` (Lemma 5.10 at the
window pair of `s`) and `stage2_T` (the competing path `X := P` conflicts with `asm E`). -/
theorem solution.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (P : List (PTile Label)) (hP : HSuccessful S m P) :
    (∃ Q : List (PTile Label), GrowsFrom S S.seedState Q ∧
        ∃ a ∈ Q, a.1 ∉ simulationZone m N) ∨
    ∃ (s : Side) (i j : ℕ), VisibleOnEllIn S m P s ∧ Lemma58Pair S m P s i j ∧
      ∃ k, (k = i ∨ k = j) ∧ ∃ D : List (PTile Label),
        EnclosingBranch S m P k D ∧
      NowhereHSuccessful m (P.take (k + 1) ++ D.dropLast) ∧
      SameVisibleGlueOnEll S m (P.take (k + 1) ++ D.dropLast) P ∧
      (∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
        HSuccessful S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) →
        TurnsFrom S s (P.take (k + 1) ++ D.take (a + 1) ++ Rp) (P.take (k + 1) ++ D) →
        ¬ Visible (P.take (k + 1) ++ D.take (a + 1) ++ Rp) k ∨
          LowerVisibleGlueOnEll S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) P) ∧
        PathsConflict (P.take (k + 1) ++ D.dropLast) P := by
  obtain ⟨hZ, hC, hT⟩ := (MW17.stage2_A.{u, v}).1 S htemp N hN m R hEP
  have hbelow := (MW17.stage2_A.{u, v}).2.1 S N m hZ hC hT
  obtain ⟨-, hwin, hclear⟩ := (MW17.stage2_A.{u, v}).2.2 S htemp N hN m hZ hC hT
  obtain ⟨s, _, _, hvis, -⟩ := MW17.stage2_record.{v} S htemp N hN m hZ hC hT P hP
  obtain ⟨i, j, hpair, hwinI, hwinJ⟩ := hwin P hP s hvis
  rcases MW17.stage2_fullvis.{v} S htemp N hN m hZ hC hT P hP s hvis i j hpair with
    hout | ⟨k, hk, D, hencl, hlow, hsame, hturn, hfull⟩
  · exact Or.inl hout
  · right
    have hvside : VSide P s k := by
      rcases hk with rfl | rfl
      · exact hpair.2.2.2.2.1
      · exact hpair.2.2.2.2.2.1
    have hwinK : MW17.P2MStage1Draft.Window S m P s k := by
      rcases hk with rfl | rfl
      · exact hwinI
      · exact hwinJ
    have hell : ell2 S m =
        2 * ((S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 2 * (m : ℤ)) + 3 := rfl
    have hcard0 : (0 : ℤ) ≤ (S.tileSet.card : ℤ) := by positivity
    have hprod0 : (0 : ℤ) ≤ (S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) :=
      mul_nonneg hcard0 (by omega)
    have hrec : MW17.P2MStage1Draft.RecordFields S m P s k D := by
      refine ⟨hvis, hencl, hlow, hsame, hturn, ⟨hvside, ?_⟩, hfull, ?_⟩
      · cases s with
        | plus =>
            obtain ⟨hw1, -⟩ := hwinK
            exact hw1
        | minus =>
            obtain ⟨-, hw2⟩ := hwinK
            exact hw2
      · intro x2 hx
        apply hclear x2
        cases s with
        | plus =>
            obtain ⟨hx1, -⟩ := hx
            omega
        | minus =>
            obtain ⟨hx1, -⟩ := hx
            obtain ⟨hw1, -⟩ := hwinK
            omega
    obtain ⟨-, -, -, -, -, -, -, -, hpsD, -⟩ := id hencl
    have hconf := MW17.stage2_T.{v} hbelow s k D hrec hP (fun _ _ => rfl) hpsD.symm
      hvside.1 rfl
    refine ⟨s, i, j, hvis, hpair, k, hk, D, hencl, hlow, hsame, hturn, ?_⟩
    obtain ⟨a, haP, t, hat, hne⟩ := hconf
    exact ⟨(a.1, t), stage4_mem_of_asm_eq_some hat, a, haP, rfl, hne⟩

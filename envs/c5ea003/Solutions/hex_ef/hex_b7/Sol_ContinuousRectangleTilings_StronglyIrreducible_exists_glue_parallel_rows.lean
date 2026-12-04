-- Prove2me | solution 1 for ContinuousRectangleTilings.StronglyIrreducible.exists_glue_parallel_rows
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T03:06:53.621636+00:00
-- url     : https://prove2.me/submissions/10248b09-f196-4319-a004-70b3e5f79ab7

import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Definitions.hex_07.hex_ca.Def_RectangleTilingsStrongIrreducibility
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Gluing parallel rows in a strongly irreducible subshift

The vertical coordinates in the finite displacement gap bound the row
separation needed for gluing. Compactness passes from finite intervals
to the two full rows at that same separation.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- A single positive height works for gluing any two origin-row patterns in
a compact-alphabet, closed, invariant, strongly irreducible planar subsystem. -/
theorem StronglyIrreducible.exists_glue_parallel_rows_p2mProof_c119c4429f06 {A : Type*}
    [TopologicalSpace A] [T2Space A] [CompactSpace A] {X : Set (Site 2 → A)}
    (hSI : StronglyIrreducible X) (hclosed : IsClosed X)
    (hshift : ∀ g, Set.MapsTo (shift g) X X) :
    ∃ H : ℕ, 0 < H ∧ ∀ x ∈ X, ∀ y ∈ X, ∃ z ∈ X,
      (∀ i : ℤ, z ![i, 0] = x ![i, 0]) ∧
      (∀ i : ℤ, z ![i, (H : ℤ)] = y ![i, 0]) := by
  classical
  obtain ⟨gap, hglue⟩ := hSI
  let H := gap.sup (fun g => (g 1).natAbs) + 1
  refine ⟨H, Nat.succ_pos _, ?_⟩
  intro x hx y hy
  let bottom (i : ℤ) : Site 2 := ![i, 0]
  let top (i : ℤ) : Site 2 := ![i, (H : ℤ)]
  let lift : Site 2 := ![0, (H : ℤ)]
  let y' := shift lift y
  have hy' : y' ∈ X := hshift lift hy
  have hyTop (i : ℤ) : y' (top i) = y (bottom i) := by
    have hsite : top i - lift = bottom i := by
      funext j
      fin_cases j <;> simp [bottom, top, lift, Pi.sub_apply]
    change y (top i - lift) = y (bottom i)
    rw [hsite]
  let indices (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)
  let tests (i : ℤ) : Set (Site 2 → A) :=
    {z | z (bottom i) = x (bottom i)} ∩ {z | z (top i) = y (bottom i)}
  let constraints (n : ℕ) := X ∩ ⋂ i ∈ indices n, tests i
  have htests (i : ℤ) : IsClosed (tests i) := by
    exact (isClosed_singleton.preimage (continuous_apply (bottom i))).inter
      (isClosed_singleton.preimage (continuous_apply (top i)))
  have hclosedN (n : ℕ) : IsClosed (constraints n) :=
    hclosed.inter (isClosed_iInter fun i => isClosed_iInter fun _ => htests i)
  have hnonempty (n : ℕ) : (constraints n).Nonempty := by
    let U := (indices n).image bottom
    let V := (indices n).image top
    have hsep : DisplacementSeparated gap U V := by
      intro u hu v hv hmem
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      have hbound := Finset.le_sup (f := fun g : Site 2 => (g 1).natAbs) hmem
      change ((bottom i - top j) 1).natAbs ≤ _ at hbound
      have hcoord : (bottom i - top j) 1 = -(H : ℤ) := by simp [bottom, top, Pi.sub_apply]
      rw [hcoord, Int.natAbs_neg, Int.natAbs_natCast] at hbound
      dsimp [H] at hbound
      omega
    obtain ⟨z, hz, hbot, htop⟩ := hglue U V hsep x hx y' hy'
    refine ⟨z, hz, Set.mem_iInter₂.mpr ?_⟩
    intro i hi
    exact ⟨hbot (Finset.mem_image_of_mem bottom hi),
      (htop (Finset.mem_image_of_mem top hi)).trans (hyTop i)⟩
  have hdecreasing (n : ℕ) : constraints (n + 1) ⊆ constraints n := by
    intro z hz
    refine ⟨hz.1, Set.mem_iInter₂.mpr ?_⟩
    intro i hi
    have hiBounds := Finset.mem_Icc.mp hi
    have hi' : i ∈ indices (n + 1) := Finset.mem_Icc.mpr (by push_cast; omega)
    exact Set.mem_iInter₂.mp hz.2 i hi'
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed constraints
    hdecreasing hnonempty (hclosedN 0).isCompact hclosedN
  have hAll (n : ℕ) : z ∈ constraints n := Set.mem_iInter.mp hz n
  have hrows (i : ℤ) : z ∈ tests i := by
    have hi : i ∈ indices i.natAbs := by
      apply Finset.mem_Icc.mpr
      omega
    exact Set.mem_iInter₂.mp (hAll i.natAbs).2 i hi
  exact ⟨z, (hAll 0).1, fun i => (hrows i).1, fun i => (hrows i).2⟩

end ContinuousRectangleTilings

theorem solution : type_of% @ContinuousRectangleTilings.StronglyIrreducible.exists_glue_parallel_rows_p2mProof_c119c4429f06 := @ContinuousRectangleTilings.StronglyIrreducible.exists_glue_parallel_rows_p2mProof_c119c4429f06

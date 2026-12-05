-- Prove2me | Definitions.hex_1b.hex_01.Def_CapacityGap_WeylBasis
-- name    : CapacityGap_WeylBasis
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:57:59.607389+00:00
-- url     : https://prove2.me/theorems/1b0161f4-a959-54d4-8705-0cd994a3f481
-- title:
--   Trace orthogonality and spanning of the physical Weyl matrices
-- statement:
--   Trace orthogonality and spanning of the physical Weyl matrices.
--
--   Multiplication by the opposite displacement is the inverse. Trace inner products vanish off the equal displacement pair.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/WeylBasis.lean

import Definitions.hex_ce.hex_5c.Def_CapacityGap_AlternatingMatrix
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! Trace orthogonality and spanning of the physical Weyl matrices. -/
noncomputable section
namespace Nonadditivity.WeylBasis
open Finset
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {V d : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d]

variable (B : LinearMap.BilinForm (ZMod p) V) (W : V → Matrix d d ℂ)
    (ha : B.IsAlt)
    (hm : ∀ v w, W v * W w = ZMod.stdAddChar (B v w / 2) • W (v+w))
    (hadj : ∀ v, W (-v)=(W v)ᴴ)
    (htr : ∀ v, (W v).trace = if v=0 then (Fintype.card d : ℂ) else 0)

include ha hm hadj in
omit [Fintype V] [DecidableEq V] [Nonempty d] in
/-- Multiplication by the opposite displacement is the inverse. -/
theorem unitary (hz : W 0 = 1) (v : V) : W v ∈ _root_.unitary (Matrix d d ℂ) := by
  apply Unitary.mem_iff.mpr
  change (W v)ᴴ * W v = 1 ∧ W v * (W v)ᴴ=1
  rw [← hadj,hm,hm]
  simp [ha v,hz]

include ha hm hadj htr in
omit [Fintype V] [DecidableEq d] [Nonempty d] in
/-- Trace inner products vanish off the equal displacement pair. -/
theorem orthogonal (v w : V) : ((W v)ᴴ * W w).trace =
    if w=v then (Fintype.card d:ℂ) else 0 := by
  rw [←hadj,hm,Matrix.trace_smul,htr]
  by_cases h : w=v
  · simp [h,ha v]
  · have hn : -v+w ≠ 0 := fun e => h (neg_add_eq_zero.mp e).symm
    simp [h,hn]





end Nonadditivity.WeylBasis



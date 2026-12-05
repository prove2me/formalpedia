-- Prove2me | Definitions.hex_8e.hex_82.Def_CapacityGap_TensorFlags
-- name    : CapacityGap_TensorFlags
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:57:10.076949+00:00
-- url     : https://prove2.me/theorems/8e82d474-8ad3-5d81-89d6-aaac78a6501c
-- title:
--   The Kraus matrices of actual positive tensor powers, expressed in
-- statement:
--   The Kraus matrices of actual positive tensor powers, expressed in
--   the coordinate-function ordering used by the physical mask estimates.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/TensorFlags.lean

import Definitions.hex_e7.hex_ca.Def_CapacityGap_Flagged
import Definitions.hex_fe.hex_20.Def_Nonadditivity_ActualConsequences
import Definitions.hex_53.hex_d4.Def_Nonadditivity_HolevoBits
import Definitions.hex_44.hex_8d.Def_Nonadditivity_HolevoTensorSuperadditivity
import Definitions.hex_00.hex_64.Def_Nonadditivity_RegularizedHolevo
import Definitions.hex_df.hex_07.Def_Nonadditivity_Scalar
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_80.hex_7c.Def_Nonadditivity_Asymptotics
import Definitions.hex_16.hex_1e.Def_Nonadditivity_HaarModel
import Definitions.hex_7b.hex_6e.Def_Nonadditivity_PositiveHolevo
import Definitions.hex_44.hex_b7.Def_Nonadditivity_Qualitative

/-! The Kraus matrices of actual positive tensor powers, expressed in
the coordinate-function ordering used by the physical mask estimates. -/
noncomputable section
namespace Nonadditivity.TensorFlags
open Channels Entropy RegularizedHolevo
open scoped Matrix Kronecker
universe u

def tuple (α : Type u) : (n : ℕ) → PositiveTensorIndex α n ≃ (Fin (n+1) → α)
  | 0 => ⟨fun x _ => x, fun v => v 0, fun _ => rfl, fun v => funext (fun i => congrArg v ((Fin.eq_zero i).symm))⟩
  | n+1 => ((tuple α n).prodCongr (Equiv.refl α)).trans
      ((Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (n+1+1) => α)))

theorem tuple_castSucc {α : Type*} (n : ℕ) (x : PositiveTensorIndex α n) (z : α) (i : Fin (n+1)) :
    tuple α (n+1) (x,z) i.castSucc = tuple α n x i := Fin.snoc_castSucc (α:=fun _ => α) z (tuple α n x) i

theorem tuple_last {α : Type*} (n : ℕ) (x : PositiveTensorIndex α n) (z : α) :
    tuple α (n+1) (x,z) (Fin.last (n+1)) = z := Fin.snoc_last (α:=fun _ => α) z (tuple α n x)

theorem tensor_kraus {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c]
    (T : KrausChannel a b c) (n : ℕ) (k : PositiveTensorIndex c n) (i : PositiveTensorIndex b n)
    (j : PositiveTensorIndex a n) :
    (positiveTensorPower T n).kraus k i j =
      ∏ x, T.kraus (tuple c n k x) (tuple b n i x) (tuple a n j x) := by
  induction n with
  | zero => simp [tuple]
  | succ n ih =>
    rcases k with ⟨k,t⟩
    rcases i with ⟨i,r⟩
    rcases j with ⟨j,s⟩
    change (positiveTensorPower T n).kraus k i j*T.kraus t r s = _
    rw [Fin.prod_univ_castSucc]
    simp_rw [tuple_castSucc,tuple_last,ih]



theorem flagged_kraus {F d K : Type*} [Fintype d] [DecidableEq d] [Fintype K]
    [Fintype F] [DecidableEq F] (w : K → ℝ) (hw : ∀ k,0≤w k) (hs : ∑ k,w k=1)
    (U : K → unitary (Matrix d d ℂ)) (flag : K → F) (k : K) (f : F) (x y : d) :
    (Flagged.channel w hw hs U flag).kraus k (f,x) y =
      if flag k=f then (Real.sqrt (w k):ℂ)*(U k : Matrix d d ℂ) x y else 0 := by
  simp [Flagged.channel, Flagged.attach, Channels.KrausChannel.randomUnitary, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Channels.selector, Prod.mk.injEq, eq_comm, Matrix.smul_apply]
  all_goals split <;> simp_all





end Nonadditivity.TensorFlags



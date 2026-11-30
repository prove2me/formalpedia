-- Prove2me | solution 1 for Wikipedia.SzemeredisTheorem.card_affineStripInBox_le
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-14T10:51:31.130105+00:00
-- url     : https://prove2.me/submissions/11a69883-6239-4af9-8d09-887c9159f8ba

/- Mechanically transplanted from https://github.com/plby/lean-proofs.git at 8822f7ddef30fadbd92e1c6ab4ed897af356af5e. Original scopes and proof bytes are oracle-derived. -/
import Definitions.hex_0d.hex_77.Def_GreenTaoPort_Wikipedia_GreenTao_LinearForms_Geometry
import Definitions.hex_15.hex_81.Def_GreenTaoPort_Wikipedia_GreenTao_LinearForms_Independence
import Definitions.hex_0c.hex_66.Def_GreenTaoPort_Wikipedia_GreenTao_Primes_ReducedResidues
import Definitions.hex_d9.hex_85.Def_GreenTaoPort_Wikipedia_GreenTao_Primes_WTrick
import Definitions.hex_89.hex_6b.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryBlockBoundary
import Definitions.hex_dc.hex_9f.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCongruenceBoundary
import Definitions.hex_9c.hex_73.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_ComplexLocalFactorControl
import Definitions.hex_fc.hex_a3.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CongruenceAverage
import Definitions.hex_7e.hex_05.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_ExceptionalPrimes
import Definitions.hex_6a.hex_e0.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_GoodPrimeAffineRank
import Definitions.hex_db.hex_90.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_GoodPrimeLocalFactorBound
import Definitions.hex_ac.hex_b3.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_LinearFormsExpansion
import Definitions.hex_eb.hex_37.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_LocalFactors
import Definitions.hex_9b.hex_56.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_PairedDivisibilityCRT
import Definitions.hex_da.hex_05.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_PairedLocalFactors
import Definitions.hex_22.hex_31.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothCutoff
import Definitions.hex_5e.hex_8f.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothCutoffFourier
import Definitions.hex_62.hex_2c.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothMajorant
import Definitions.hex_e8.hex_21.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_TruncatedDivisorSum
import Definitions.hex_c2.hex_60.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_WTrickedLocalFactors
import Definitions.hex_70.hex_1a.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Finite_Mean
import Definitions.hex_e0.hex_b5.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_LinearForms_Basic
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic
import Theorems.hex_9c.hex_61.Thm_Wikipedia_SzemeredisTheorem_eq_of_affine_eval_eq_of_eq_off_unit

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

section







/-!
# Congruence averages on finite boxes

This file supplies the elementary finite-arithmetic layer used after expanding
the Selberg sieve weight.  A finite family of divisor moduli is combined by an
LCM, while a function depending only on coordinatewise residues is averaged
exactly over boxes whose side lengths are multiples of that LCM.

There are two equivalent box models:

* `natBox side` is the literal finset of natural-valued points satisfying
  `x i < side i`;
* `FiniteBox side` is the finite type `∀ i, Fin (side i)`.

The second model makes quotient--remainder reindexing transparent, and
`boxSum_eq_sum_natBox` transports its sums back to the literal finset.
-/

namespace Wikipedia.SzemeredisTheorem

open scoped BigOperators

/-! ## LCM bounds -/









/-! ## Finite boxes -/





@[simp]
theorem card_natBox {ι : Type*} [Fintype ι] [DecidableEq ι]
    (side : ι → ℕ) :
    (natBox side).card = ∏ i, side i := by
  simp [natBox]











/-! ## Coordinatewise periodicity and exact box sums -/



























/-! ## Exact means -/









/-! ## Trimming and explicit boundary loss -/































end Wikipedia.SzemeredisTheorem

end

section



/-!
# Carry-block boundaries for the cyclic CFZ lift

The standard representative of a CFZ form modulo `N` is not periodic in the
natural input coordinates.  This file gives the unconditional replacement
for the false periodicity step.

We divide the standard box into coordinatewise quotient blocks of side `D`.
On a block where every selected CFZ carry is constant, the cyclic lift is an
ordinary affine form with a carry-dependent constant.  A block on which one
carry changes must cross a hyperplane at an integral multiple of `N`.
Because CFZ coefficients are bounded and every CFZ form has a coefficient
equal to `1` or `-1`, the union of all such blocks has an explicit
codimension-one cardinality bound.
-/

namespace Wikipedia.SzemeredisTheorem

open scoped BigOperators

/-! ## Coordinate quotient blocks -/



















/-! ## A generic unit-coefficient strip count -/



@[simp]
theorem mem_affineStripInBox {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {N L : ℕ} {ψ : AffineForm ι ℤ} {a : ℤ}
    {x : ι → ℕ} :
    x ∈ affineStripInBox N L ψ a ↔
      x ∈ natBox (fun _ : ι => N) ∧
        Int.natAbs
          (ψ.eval (fun i => (x i : ℤ)) - a) ≤ L := by
  simp [affineStripInBox]





/-! ## CFZ coefficient and block-diameter facts -/





/-! ## Carry-change hyperplanes -/

























/-! ## Explicit bad-point counts -/

















/-! ## Carry-adjusted affine block model -/































/-! ## A normalized disagreement bound -/





















/-! ## Carry-dependent affine residue model -/















end Wikipedia.SzemeredisTheorem

end
/-!
# Carry-block boundaries for the cyclic CFZ lift

The standard representative of a CFZ form modulo `N` is not periodic in the
natural input coordinates.  This file gives the unconditional replacement
for the false periodicity step.

We divide the standard box into coordinatewise quotient blocks of side `D`.
On a block where every selected CFZ carry is constant, the cyclic lift is an
ordinary affine form with a carry-dependent constant.  A block on which one
carry changes must cross a hyperplane at an integral multiple of `N`.
Because CFZ coefficients are bounded and every CFZ form has a coefficient
equal to `1` or `-1`, the union of all such blocks has an explicit
codimension-one cardinality bound.
-/
open Wikipedia.SzemeredisTheorem
open scoped BigOperators
/-! ## Coordinate quotient blocks -/
/-! ## A generic unit-coefficient strip count -/

open Wikipedia.SzemeredisTheorem in
/-- A unit-coefficient affine strip of half-width `L` contains at most
`(2L+1) N^(t-1)` points of an `N`-box. -/
theorem solution
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N L : ℕ) (ψ : AffineForm ι ℤ) (a : ℤ)
    (v : ι)
    (hunit :
      ψ.coefficient v = 1 ∨ ψ.coefficient v = -1) :
    (affineStripInBox N L ψ a).card ≤
      (2 * L + 1) * N ^ (Fintype.card ι - 1) := by
  classical
  let target :
      Finset (({i : ι // i ≠ v} → ℕ) × ℤ) :=
    (natBox (fun _ : {i : ι // i ≠ v} => N)).product
      (Finset.Icc (-(L : ℤ)) (L : ℤ))
  let encode : (ι → ℕ) →
      (({i : ι // i ≠ v} → ℕ) × ℤ) :=
    fun x =>
      (fun i => x i.1,
        ψ.eval (fun i => (x i : ℤ)) - a)
  have hmaps :
      Set.MapsTo encode
        (affineStripInBox N L ψ a : Set (ι → ℕ))
        (target : Set (({i : ι // i ≠ v} → ℕ) × ℤ)) := by
    intro x hx
    have hx' := mem_affineStripInBox.mp hx
    have habsZ :
        |ψ.eval (fun i => (x i : ℤ)) - a| ≤ (L : ℤ) := by
      have hcast :
          (Int.natAbs
              (ψ.eval (fun i => (x i : ℤ)) - a) : ℤ) ≤
            (L : ℤ) := by
        exact_mod_cast hx'.2
      simpa only [Int.natCast_natAbs] using hcast
    change encode x ∈ target
    apply Finset.mem_product.mpr
    dsimp only [encode]
    constructor
    · rw [mem_natBox]
      intro i
      exact mem_natBox.mp hx'.1 i.1
    · simpa only [Finset.mem_Icc] using (abs_le.mp habsZ)
  have hinj :
      Set.InjOn encode
        (affineStripInBox N L ψ a : Set (ι → ℕ)) := by
    intro x _hx y _hy hencode
    apply eq_of_affine_eval_eq_of_eq_off_unit ψ v hunit
    · have hsecond := congrArg Prod.snd hencode
      dsimp [encode] at hsecond
      omega
    · intro i hiv
      have hfirst := congrArg Prod.fst hencode
      exact congrFun hfirst ⟨i, hiv⟩
  have hcard :
      (affineStripInBox N L ψ a).card ≤ target.card :=
    Finset.card_le_card_of_injOn encode hmaps hinj
  have hIcc :
      (Finset.Icc (-(L : ℤ)) (L : ℤ)).card =
        2 * L + 1 := by
    rw [Int.card_Icc]
    norm_num
    rw [show
      (L : ℤ) + 1 + (L : ℤ) =
        ((2 * L + 1 : ℕ) : ℤ) by
          push_cast
          ring]
    exact Int.toNat_natCast _
  calc
    (affineStripInBox N L ψ a).card ≤ target.card := hcard
    _ = (2 * L + 1) * N ^ (Fintype.card ι - 1) := by
      simp [target, hIcc, Fintype.card_subtype_compl, mul_comm]

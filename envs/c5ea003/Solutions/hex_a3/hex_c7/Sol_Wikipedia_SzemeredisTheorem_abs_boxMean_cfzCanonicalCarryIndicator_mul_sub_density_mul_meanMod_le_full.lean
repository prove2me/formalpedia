-- Prove2me | solution 1 for Wikipedia.SzemeredisTheorem.abs_boxMean_cfzCanonicalCarryIndicator_mul_sub_density_mul_meanMod_le_full
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-14T10:53:10.904636+00:00
-- url     : https://prove2.me/submissions/7985c7bf-2546-4aa1-9783-f3a32908eb48

/- Mechanically transplanted from https://github.com/plby/lean-proofs.git at 8822f7ddef30fadbd92e1c6ab4ed897af356af5e. Original scopes and proof bytes are oracle-derived. -/
import Definitions.hex_0d.hex_77.Def_GreenTaoPort_Wikipedia_GreenTao_LinearForms_Geometry
import Definitions.hex_15.hex_81.Def_GreenTaoPort_Wikipedia_GreenTao_LinearForms_Independence
import Definitions.hex_0c.hex_66.Def_GreenTaoPort_Wikipedia_GreenTao_Primes_ReducedResidues
import Definitions.hex_d9.hex_85.Def_GreenTaoPort_Wikipedia_GreenTao_Primes_WTrick
import Definitions.hex_59.hex_b1.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCanonicalCarryCellDiscrepancy
import Definitions.hex_4e.hex_c5.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCanonicalCarryCellPartition
import Definitions.hex_89.hex_6b.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryBlockBoundary
import Definitions.hex_d7.hex_35.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryBlockEulerBridge
import Definitions.hex_dc.hex_9f.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCongruenceBoundary
import Definitions.hex_9c.hex_73.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_ComplexLocalFactorControl
import Definitions.hex_7b.hex_70.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_ComplexZetaModelComparison
import Definitions.hex_fc.hex_a3.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CongruenceAverage
import Definitions.hex_2d.hex_a4.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CyclicMajorant
import Definitions.hex_7e.hex_05.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_ExceptionalPrimes
import Definitions.hex_e8.hex_8b.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_FourierZetaParameters
import Definitions.hex_6a.hex_e0.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_GoodPrimeAffineRank
import Definitions.hex_db.hex_90.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_GoodPrimeLocalFactorBound
import Definitions.hex_ac.hex_b3.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_LinearFormsExpansion
import Definitions.hex_eb.hex_37.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_LocalFactors
import Definitions.hex_71.hex_74.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_MultivariateFourierExpansion
import Definitions.hex_9b.hex_56.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_PairedDivisibilityCRT
import Definitions.hex_da.hex_05.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_PairedLocalFactors
import Definitions.hex_22.hex_31.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothCutoff
import Definitions.hex_5e.hex_8f.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothCutoffFourier
import Definitions.hex_eb.hex_e3.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothCutoffFourierProductTail
import Definitions.hex_15.hex_54.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothCutoffFourierTail
import Definitions.hex_62.hex_2c.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothMajorant
import Definitions.hex_e8.hex_21.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_TruncatedDivisorSum
import Definitions.hex_7e.hex_1b.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_WTrickedGoodPrime
import Definitions.hex_c2.hex_60.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_WTrickedLocalFactors
import Definitions.hex_7f.hex_76.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_ZetaNearOne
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
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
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
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic
import Theorems.hex_f5.hex_69.Thm_Wikipedia_SzemeredisTheorem_abs_boxMean_cfzCanonicalCarryIndicator_mul_sub_density_mul_meanMod_le
import Theorems.hex_6b.hex_d6.Thm_Wikipedia_SzemeredisTheorem_abs_boxMean_sub_trimmedBoxMean_le_boundary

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
theorem card_finiteBox {ι : Type*} [Fintype ι] [DecidableEq ι]
    (side : ι → ℕ) :
    Fintype.card (FiniteBox side) = ∏ i, side i := by
  simp [FiniteBox]







/-! ## Coordinatewise periodicity and exact box sums -/



























/-! ## Exact means -/









/-! ## Trimming and explicit boundary loss -/































end Wikipedia.SzemeredisTheorem

end

section




/-!
# Normalized averages on finite types

The Green--Tao argument repeatedly averages real-valued functions over finite
cyclic groups and finite products of such groups.  This file fixes one
normalization and records the elementary algebraic and order lemmas used by
the transference layer.
-/

namespace Wikipedia.SzemeredisTheorem

open scoped BigOperators





























theorem const_le_mean {α : Type*} [Fintype α] [Nonempty α]
    {f : α → ℝ} {c : ℝ} (hf : ∀ x, c ≤ f x) :
    c ≤ mean f := by
  simpa using mean_mono (f := fun _ => c) (g := f) hf





end Wikipedia.SzemeredisTheorem

end

section



/-!
# Geometry of integer affine-form systems

The Goldston--Yıldırım estimate is stated for finite systems of integer
affine forms with nonzero, pairwise non-proportional coefficient vectors and
uniformly bounded coefficients.  This file packages those hypotheses and
verifies them for the Conlon--Fox--Zhao progression forms.
-/

namespace Wikipedia.SzemeredisTheorem

namespace AffineForm





end AffineForm











@[simp]
theorem cfzAffineForm_constant {k : ℕ} (q : CFZFormIndex k) :
    (cfzAffineForm q).constant = 0 :=
  rfl

@[simp]
theorem cfzAffineForm_coefficient {k : ℕ}
    (q : CFZFormIndex k) :
    (cfzAffineForm q).coefficient = cfzCoefficient q :=
  rfl









end Wikipedia.SzemeredisTheorem

end

section



/-!
# Finite-box congruence boundaries for the CFZ divisor expansion

This file isolates the exact finite-box step between the divisor expansion
and the prime-local arithmetic.  It has three layers.

* A normalized boundary estimate compares a bounded periodic function on a
  natural box with its exact residue-class mean.
* Coordinatewise `Fin`/`ZMod` equivalences identify the mean on a
  `CubePoint k N` with the corresponding natural box mean.
* For the cyclic representative used by `cfzWTrickedLinearValue`, periodicity
  modulo a divisor modulus `D` is proved under the precise compatibility
  hypothesis `D ∣ W * N`.

The compatibility hypothesis in the last item is mathematically necessary
for this direct rectangular trimming argument: reducing a form modulo `N`
can change an integer lift by a multiple of `N`, and the subsequent
`W`-trick changes its value by a multiple of `W * N`.  Without divisibility
by `D`, an unconditional treatment must subdivide the box into carry cells
on which every modular reduction has a fixed integer lift.
-/

namespace Wikipedia.SzemeredisTheorem

open scoped BigOperators

/-! ## Why cyclic representatives need a compatibility or carry argument -/





/-! ## Weighted lifts through two moduli -/



/-! ## Natural representatives of CFZ cube points -/









/-! ## Canonical carry cells -/

















/-! ## Divisibility indicators modulo a common multiple -/







/-! ## Exact finite-box and residue-vector reindexing -/

/-- `boxMean` is the ordinary normalized mean on its typed finite box. -/
theorem boxMean_eq_mean_finiteBox
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (side : ι → ℕ) (F : (ι → ℕ) → ℝ) :
    boxMean side F =
      mean (fun x : FiniteBox side => F (fun i => x i)) := by
  rw [boxMean, boxSum, mean, Fintype.expect_eq_sum_div_card,
    card_finiteBox]
  simp only [Nat.cast_prod]







/-- The exact residue-box mean can be reindexed by standard `ZMod`
representatives. -/
theorem meanMod_eq_mean_zmodVector
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ℕ) [NeZero D] (F : (ι → ℕ) → ℝ) :
    meanMod D F =
      mean (fun x : ι → ZMod D => F (fun i => (x i).val)) := by
  rw [meanMod, boxMean_eq_mean_finiteBox]
  unfold mean
  apply Fintype.expect_equiv (finiteBoxEquivZModVector D)
  intro x
  congr 1
  funext i
  exact (ZMod.val_natCast_of_lt (x i).isLt).symm

/-! ## Reindexing the cyclic CFZ cube -/







/-! ## CFZ periodicity under lift compatibility -/







/-! ## The exact affine residue model -/













/-! ## Normalized trimming loss -/



/-- A globally bounded function has a bounded exact residue-class mean. -/
theorem abs_meanMod_le_of_abs_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℕ} (hD : 0 < D)
    (F : (ι → ℕ) → ℝ) (B : ℝ)
    (hF : ∀ x, |F x| ≤ B) :
    |meanMod D F| ≤ B := by
  let : NeZero D := ⟨hD.ne'⟩
  rw [meanMod_eq_mean_zmodVector]
  apply abs_le.mpr
  constructor
  · exact const_le_mean fun x => neg_le_of_abs_le (hF fun i => (x i).val)
  · exact mean_le_of_le_const fun x => le_of_abs_le (hF fun i => (x i).val)



/-! ## Paired divisibility specialization -/









end Wikipedia.SzemeredisTheorem

end

section



/-!
# Residue discrepancy on canonical CFZ carry cells

The canonical carry partition freezes the affine family independently of
all divisor choices.  To use it in the divisor expansion, one must still
average a periodic residue function on each carry fiber.

This file starts that comparison at the exact level.  A block indicator
tests the carry vector at the lower corner of a side-`D` quotient block.
On the coordinatewise box trimmed to a multiple of `D`, that indicator
depends only on the quotient coordinate.  It is therefore independent of
every `D`-periodic residue function, and their normalized mean factors
exactly.

The next lemmas compare this block indicator with the genuine canonical
cell indicator.  They can disagree only on the already-counted family
carry-bad set.  Together with the outer trimming boundary this yields the
required `O_{k,m}(D/N)` discrepancy without introducing a new geometric
axiom.
-/

namespace Wikipedia.SzemeredisTheorem

open scoped BigOperators

/-! ## Point and quotient-block indicators -/





theorem abs_cfzCanonicalCarryIndicator_le_one
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {k N : ℕ} [NeZero N]
    (forms : κ → CFZFormIndex k)
    (carry : κ → ℤ)
    (x : CFZVariable k → ℕ) :
    |cfzCanonicalCarryIndicator (N := N) forms carry x| ≤ 1 := by
  unfold cfzCanonicalCarryIndicator
  split <;> norm_num







/-! ## The carry-bad set inside the complete-block box -/









/-! ## Exact quotient/residue factorization -/





/-! ## Point/block comparison on the trimmed box -/





/-! ## Canonical-cell residue discrepancy on the trimmed box -/



/-! ## Full-box discrepancy -/



end Wikipedia.SzemeredisTheorem

end
/-!
# Residue discrepancy on canonical CFZ carry cells

The canonical carry partition freezes the affine family independently of
all divisor choices.  To use it in the divisor expansion, one must still
average a periodic residue function on each carry fiber.

This file starts that comparison at the exact level.  A block indicator
tests the carry vector at the lower corner of a side-`D` quotient block.
On the coordinatewise box trimmed to a multiple of `D`, that indicator
depends only on the quotient coordinate.  It is therefore independent of
every `D`-periodic residue function, and their normalized mean factors
exactly.

The next lemmas compare this block indicator with the genuine canonical
cell indicator.  They can disagree only on the already-counted family
carry-bad set.  Together with the outer trimming boundary this yields the
required `O_{k,m}(D/N)` discrepancy without introducing a new geometric
axiom.
-/
open Wikipedia.SzemeredisTheorem
open scoped BigOperators
/-! ## Point and quotient-block indicators -/
/-! ## The carry-bad set inside the complete-block box -/
/-! ## Exact quotient/residue factorization -/
/-! ## Point/block comparison on the trimmed box -/
/-! ## Canonical-cell residue discrepancy on the trimmed box -/
/-! ## Full-box discrepancy -/

open Wikipedia.SzemeredisTheorem in
/-- Full canonical-cell discrepancy.  The first term is the outer
incomplete-block boundary; the second is the carry-transition boundary on
the complete-block box. -/
theorem
    solution
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {k N D : ℕ} [NeZero N]
    (hD : 0 < D) (hDN : D ≤ N)
    (forms : κ → CFZFormIndex k)
    (carry : κ → ℤ)
    (F : (CFZVariable k → ℕ) → ℝ)
    (hperiodic : PeriodicInEachCoordinate F D)
    (hFbound : ∀ x, |F x| ≤ 1) :
    |boxMean
          (fun _ : CFZVariable k => N)
          (fun x =>
            cfzCanonicalCarryIndicator
                (N := N) forms carry x *
              F x) -
        boxMean
            (fun _ : CFZVariable k => N)
            (cfzCanonicalCarryIndicator
              (N := N) forms carry) *
          meanMod D F| ≤
      4 *
          (((∏ _v : CFZVariable k, N) -
              ∏ _v : CFZVariable k,
                trimToMultiple D N : ℕ) : ℝ) /
            ∏ _v : CFZVariable k, (N : ℝ) +
        2 *
          (((cfzTrimmedFamilyCarryBadPoints
              (N := N) D forms).card : ℝ) /
            ∏ _v : CFZVariable k,
              (trimToMultiple D N : ℝ)) := by
  let fullSide : CFZVariable k → ℕ := fun _ => N
  let trimSide : CFZVariable k → ℕ :=
    fun _ => trimToMultiple D N
  let pointI : (CFZVariable k → ℕ) → ℝ :=
    cfzCanonicalCarryIndicator (N := N) forms carry
  let A : ℝ := boxMean fullSide (fun x => pointI x * F x)
  let A' : ℝ := boxMean trimSide (fun x => pointI x * F x)
  let C : ℝ := boxMean fullSide pointI
  let C' : ℝ := boxMean trimSide pointI
  let μ : ℝ := meanMod D F
  let outer : ℝ :=
    2 *
      (((∏ _v : CFZVariable k, N) -
          ∏ _v : CFZVariable k,
            trimToMultiple D N : ℕ) : ℝ) /
        ∏ _v : CFZVariable k, (N : ℝ)
  let bad : ℝ :=
    ((cfzTrimmedFamilyCarryBadPoints
        (N := N) D forms).card : ℝ) /
      ∏ _v : CFZVariable k,
        (trimToMultiple D N : ℝ)
  have hpointMulBound :
      ∀ x, |pointI x * F x| ≤ 1 := by
    intro x
    rw [abs_mul]
    calc
      |pointI x| * |F x| ≤ 1 * 1 := by
        gcongr
        · exact
            abs_cfzCanonicalCarryIndicator_le_one
              forms carry x
        · exact hFbound x
      _ = 1 := by norm_num
  have hAouter : |A - A'| ≤ outer := by
    have h :=
      abs_boxMean_sub_trimmedBoxMean_le_boundary
        D fullSide
        (fun x => pointI x * F x) 1
        hD (fun _ => hDN) hpointMulBound
    have htrimSide :
        trimmedSide D fullSide = trimSide := by
      rfl
    rw [htrimSide] at h
    dsimp only [fullSide, trimSide] at h
    simpa only [A, A', outer, fullSide, trimSide,
      mul_one] using h
  have hCouter : |C - C'| ≤ outer := by
    have h :=
      abs_boxMean_sub_trimmedBoxMean_le_boundary
        D fullSide pointI 1
        hD (fun _ => hDN)
        (fun x =>
          abs_cfzCanonicalCarryIndicator_le_one
            forms carry x)
    have htrimSide :
        trimmedSide D fullSide = trimSide := by
      rfl
    rw [htrimSide] at h
    dsimp only [fullSide, trimSide] at h
    simpa only [C, C', outer, fullSide, trimSide,
      mul_one] using h
  have htrim : |A' - C' * μ| ≤ 2 * bad := by
    simpa only [A', C', μ, bad, trimSide, pointI] using
      abs_boxMean_cfzCanonicalCarryIndicator_mul_sub_density_mul_meanMod_le
        hD hDN forms carry F hperiodic hFbound
  have hμ : |μ| ≤ 1 := by
    simpa only [μ] using
      abs_meanMod_le_of_abs_le hD F 1 hFbound
  have houter_nonneg : 0 ≤ outer := by
    dsimp only [outer]
    positivity
  have hbad_nonneg : 0 ≤ bad := by
    dsimp only [bad]
    positivity
  have hdecomp :
      A - C * μ =
        (A - A') + (A' - C' * μ) + (C' - C) * μ := by
    ring
  have hfinal : |A - C * μ| ≤ 2 * outer + 2 * bad := by
    rw [hdecomp]
    calc
      |(A - A') + (A' - C' * μ) + (C' - C) * μ| ≤
          |A - A'| + |A' - C' * μ| +
            |(C' - C) * μ| := by
        have h₁ :=
          abs_add_le
            ((A - A') + (A' - C' * μ))
            ((C' - C) * μ)
        have h₂ := abs_add_le (A - A') (A' - C' * μ)
        linarith
      _ = |A - A'| + |A' - C' * μ| +
            |C' - C| * |μ| := by
        rw [abs_mul]
      _ ≤ outer + 2 * bad + outer * 1 := by
        gcongr
        simpa only [abs_sub_comm] using hCouter
      _ = 2 * outer + 2 * bad := by ring
  convert hfinal using 1
  dsimp only [A, C, μ, outer, bad, fullSide, pointI]
  ring

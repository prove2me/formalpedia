-- Prove2me | Theorems.hex_e7.hex_8e.Thm_OAI_NumberTheory_Beal_Calibration_Taper_ec37776_1378_1_629_q852
-- name    : OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_629_q852
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-18T03:01:55.804818+00:00
-- url     : https://prove2.me/theorems/e78e36f8-9caa-52e5-a294-4c7e7e933d13
-- title:
--   OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_629_q852: intermediate lemma from OpenAI, Beal's conjecture and primes of order three (openai/math family 385)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `Beal_Conjecture`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Beal's conjecture and primes of order three (openai/math family 385)*, OpenAI Math Release, December 14, 2026, result family 385, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_629` of [lean/OAI/NumberTheory/Beal/Calibration/Taper.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Calibration/Taper.lean) at commit d8a83e9, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Beal.Calibration.Taper`, with `open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral WindowPrice`, `open scoped BigOperators`):
--
--   ```lean
--   theorem ec37776_1378_1_629_q852 :
--       ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (ec_h2 : @IsGalois.{0, 0} Rat Rat.instField K ec_h0 (@DivisionRing.toRatAlgebra.{0} K (@Field.toDivisionRing.{0} K ec_h0) (@NumberField.to_charZero.{0} K ec_h0 ec_h1))), OAI.NumberTheory.Beal.Profiles → @OAI.NumberTheory.Beal.JetAPI K ec_h0 ec_h1 ec_h2 → ∀ (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A), Nonempty.{1} A → ∀ (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (y : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (U t H : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) q → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) → @OAI.NumberTheory.Beal.Calibration.Taper.Aux K ec_h0 ec_h1 s v y → @Dvd.dvd.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@semigroupDvd.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@SemigroupWithZero.toSemigroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NonUnitalSemiring.toSemigroupWithZero.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NonUnitalCommSemiring.toNonUnitalSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NonUnitalCommRing.toNonUnitalCommSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toNonUnitalCommRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0))))))) (@Nat.cast.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@AddMonoidWithOne.toNatCast.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Ring.toAddGroupWithOne.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0))))) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v))) (@OAI.NumberTheory.Beal.Stage.δ K ec_h0 q (@OAI.NumberTheory.Beal.Packet.stage K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))) → ∀ (N : Nat), @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) N → @Dvd.dvd.{0} Nat Nat.instDvd (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) N → (∀ (x : A) (i : OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)), @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@OAI.NumberTheory.Beal.Calibration.State.d K ec_h0 ec_h1 s q A S x) (@OAI.NumberTheory.Beal.Calibration.Act.h K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s) (@OAI.NumberTheory.Beal.Calibration.Act.pure K ec_h0 ec_h1 s U t) i))) → @LE.le.{0} Real ec37776_1378_1_47 (ec37776_1378_1_249 K ec_h0 ec_h1 O s q A ec_h5 S U t H N) (ec37776_1378_1_56 (ec37776_1378_1_240 K ec_h0 ec_h1 O s q A ec_h5 S U t H N) (ec37776_1378_1_280 K ec_h0 ec_h1 s q A ec_h5 S v H))
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Beal.Calibration.Letter`, `OAI.NumberTheory.Beal.Stage`, `OAI.NumberTheory.Transcendence.Arith.FinPlace`, `OAI.NumberTheory.Beal.Calibration.Act` and `OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime` (definitions bundle `OAIQ852BL001` of this split); `OAI.NumberTheory.Beal.JetAPI`, `OAI.NumberTheory.Beal.Profiles`, `OAI.NumberTheory.Beal.Calibration.State`, `OAI.NumberTheory.Beal.Packet`, `OAI.NumberTheory.Beal.Spectral.Input`, `OAI.NumberTheory.Beal.Calibration.Act.pure` and `OAI.NumberTheory.Beal.Calibration.Taper.Aux` (definitions bundle `OAIQ852BL005` of this split); `OAI.NumberTheory.Beal.WindowPrice.System` (definitions bundle `OAIQ852BL010` of this split); `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_47` (definitions bundle `OAIQ852BL011` of this split); `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_240`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_249`, `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_280` and `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_56` (definitions bundle `OAIQ852BL014` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_631_q852` of this split imports it.
-- source:
--   OpenAI, Beal's conjecture and primes of order three (openai/math family 385), OpenAI Math Release, December 14, 2026, https://github.com/openai/math (result family 385; paper: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md; Apache License 2.0); Lean: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Calibration/Taper.lean (declaration OAI.NumberTheory.Beal.Calibration.Taper.ec37776_1378_1_629)

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.WithTop
import Definitions.hex_09.hex_15.Def_OAIQ852BL014

section

attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration
open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral WindowPrice
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K]
  (O : WindowPrice.System K)

namespace Taper

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
    (S : State s q A)
    {v : FinPlace K} {y : Fin 2} {U t H : ℝ}

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] [Fintype A] [Nonempty A] in
theorem ec37776_1378_1_629_q852 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (ec_h2 : @IsGalois.{0, 0} Rat Rat.instField K ec_h0 (@DivisionRing.toRatAlgebra.{0} K (@Field.toDivisionRing.{0} K ec_h0) (@NumberField.to_charZero.{0} K ec_h0 ec_h1))), OAI.NumberTheory.Beal.Profiles → @OAI.NumberTheory.Beal.JetAPI K ec_h0 ec_h1 ec_h2 → ∀ (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (ec_h5 : Fintype.{0} A), Nonempty.{1} A → ∀ (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (y : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (U t H : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) q → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@OAI.NumberTheory.Beal.Calibration.State.top K ec_h0 ec_h1 s q A S) → @OAI.NumberTheory.Beal.Calibration.Taper.Aux K ec_h0 ec_h1 s v y → @Dvd.dvd.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@semigroupDvd.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@SemigroupWithZero.toSemigroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NonUnitalSemiring.toSemigroupWithZero.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NonUnitalCommSemiring.toNonUnitalSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NonUnitalCommRing.toNonUnitalCommSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toNonUnitalCommRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0))))))) (@Nat.cast.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@AddMonoidWithOne.toNatCast.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Ring.toAddGroupWithOne.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0))))) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v))) (@OAI.NumberTheory.Beal.Stage.δ K ec_h0 q (@OAI.NumberTheory.Beal.Packet.stage K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))) → ∀ (N : Nat), @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) N → @Dvd.dvd.{0} Nat Nat.instDvd (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) (@OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1 v)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) N → (∀ (x : A) (i : OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)), @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@OAI.NumberTheory.Beal.Calibration.State.d K ec_h0 ec_h1 s q A S x) (@OAI.NumberTheory.Beal.Calibration.Act.h K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s) (@OAI.NumberTheory.Beal.Calibration.Act.pure K ec_h0 ec_h1 s U t) i))) → @LE.le.{0} Real ec37776_1378_1_47 (ec37776_1378_1_249 K ec_h0 ec_h1 O s q A ec_h5 S U t H N) (ec37776_1378_1_56 (ec37776_1378_1_240 K ec_h0 ec_h1 O s q A ec_h5 S U t H N) (ec37776_1378_1_280 K ec_h0 ec_h1 s q A ec_h5 S v H)) := by
  sorry

end Taper

open Taper

end OAI.NumberTheory.Beal.Calibration
end
end
end

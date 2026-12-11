-- Prove2me | Theorems.hex_f7.hex_dc.Thm_GRHPack_isPolar_primeError
-- name    : GRHPack.isPolar_primeError
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T18:58:36.306032+00:00
-- url     : https://prove2.me/theorems/f7dcc3ca-9120-50b7-b05b-7fea6a9318d3
-- title:
--   v ↦ R_M(e^v) is polar, with residues from the zeros of L(s, ξ) and L(s, ξ·(·/d)) (GRHPack)
-- statement:
--   **Statement.** Let $d$ be a prime with $d \equiv 7 \pmod 8$ and let $M \ge 1$ be prime to $d$. Then the function $E(v) = R_M(e^v)$ of a real variable $v$ is polar (`GRHPack.IsPolar`) with residue function
--   $$r(s) = \frac{1}{\varphi(M)\, s(1-s)} \sum_{\xi \bmod M} \Big(\operatorname{ord}_s \tilde L(\cdot, \xi) - \operatorname{ord}_s \tilde L(\cdot, \xi\cdot(\cdot/d))\Big),$$
--   the sum over all Dirichlet characters $\xi$ mod $M$. Here $R_M(x)$ is the prime error `GRHPack.primeError d M x`, $\tilde L$ is `GRHPack.entireL`, $\xi\cdot(\cdot/d)$ is the character mod $Md$ `GRHPack.quadTwist ξ d`, and $\operatorname{ord}_s f$ is Mathlib's `analyticOrderNatAt f s`.
--
--   Unfolded, `IsPolar` says: $E$ is Borel measurable, and there are a real $C$ and a function $\Phi : \mathbb C \to \mathbb C$, meromorphic on all of $\mathbb C$, with $|E(v)| \le C e^v$ for $v \ge 0$, $\Phi(s) = \int_0^\infty E(v) e^{(1-s)v}\,dv$ for $\operatorname{Re} s > 2$, $(s-1)\Phi(s)$ analytic on $\operatorname{Re} s \ge 1$, and $(z-\rho)\Phi(z) \to r(\rho)$ as $z \to \rho$, $z \ne \rho$, for every $\rho$ with $\operatorname{Re}\rho > 0$. In words: the Mellin transform of the prime error, a sum of $\Lambda(\nu)(1 - (\nu/d))$ over $\nu \equiv 1 \pmod M$ less its expected value, continues meromorphically, with at most simple poles in $\operatorname{Re} s > 0$ at the zeros of these $L$-functions, of the residues above.
--
--   **The objects.** $R_M(x) = \sum_{\nu \le x} \lambda(\nu)(1/\nu - 1/x) - \log x/\varphi(M) - \operatorname{Re} D(1)$, where $\lambda(\nu) = \Lambda(\nu)(1 - (\nu/d))$ for $\nu \equiv 1 \pmod M$ and $0$ otherwise, $\Lambda$ is von Mangoldt's function, $(\nu/d)$ the Legendre symbol, and $D(s) = \varphi(M)^{-1}\big(\sum_\xi (\tilde L'/\tilde L(s, \xi\cdot(\cdot/d)) - \tilde L'/\tilde L(s, \xi)) - 1\big)$, with Mathlib's `logDeriv` (value $0$ where its argument vanishes). $\tilde L(s, \chi)$ is $L(s, \chi)$ for a non-principal $\chi$ and Mathlib's entire continuation of $(s-1)L(s,\chi)$ for the principal one (at $s = 1$ the value $\prod_{p \mid N}(1 - 1/p)$). The bundles `Def_GRHPackT001` (the prime error and $\tilde L$) and `Def_GRHPackT002` (`IsPolar`) state these definitions.
--
--   **Junk values and edge cases.**
--   - The orders are natural numbers, cast to $\mathbb C$ before they are subtracted, so a difference can be negative. Mathlib's `analyticOrderNatAt` is $0$ at a point where the function is not analytic, and also where it vanishes identically near the point.
--   - Division is Lean's: $x/0 = 0$, so $r(0) = r(1) = 0$. The value $r(1) = 0$ is what `IsPolar` itself forces (it allows no pole of $\Phi$ at $1$), so the statement asserts in particular that the transform has no pole at $s = 1$.
--   - $E(v)$ is defined for every real $v$; for $v < 0$ the prime sums are empty, and the growth bound is asked only for $v \ge 0$.
--   - $M = 1$ is allowed.
--
--   **Role.** The source uses this lemma twice: in the one-sided criterion `GRHPack.entireL_ne_zero_of_primeError_le` (level 1), where Landau's lemma turns a one-sided bound for $R_M$ into a zero-free half-plane, and in the proof of `GRHPack.eventually_primeError_le_rpow`, where `GRHPack.IsPolar.exists_window_sub_mul_le` is applied to $R_{N_0}$ and $R_1$.
--
--   Source: `isPolar_primeError` in `grh-compact/src/New/Endgame/PrimeError.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/PrimeError.lean#L69) (Anthropic, Apache-2.0), stated exactly as there, in the port to Lean 4.33.1 and Mathlib 0df444a3 with every declaration under the namespace `GRHPack`. The proof is Levent Alpöge's, with Claude.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions, https://github.com/lsernau/grh-lean (commit 72fead1, folder grh-compact/src; Apache-2.0); ported to Lean 4.33.1 and Mathlib 0df444a3 and every declaration moved under the namespace GRHLean. The proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf); https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/PrimeError.lean#L69, lemma isPolar_primeError (weighted non-split prime sums; their Mellin transform has poles at zeros of L-functions) Packed copy for a shorter route: namespace GRHLean renamed GRHPack, imports pointed at the packed GRHPack bundles, and the per-section scaffolding repeated from the source modules (empty sections, unused variable/open lines, repeated set_option) removed. Declarations are unchanged. Original: GRHLean.isPolar_primeError (1b7c4067-d80c-47fc-8d2d-4c9282ae03f6).

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.FinEnum
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.Star
import Mathlib.Data.Rat.Star
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Separation.CompletelyRegular
import Definitions.hex_2d.hex_12.Def_GRHPackT001
import Definitions.hex_f5.hex_d2.Def_GRHPackT002

set_option maxHeartbeats 4000000

namespace GRHPack
attribute [-instance] _root_.GRHPack.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousConstSMul_solutions _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions
set_option maxSynthPendingDepth 3

open GRHPack

noncomputable section

open _root_.ArithmeticFunction _root_.DirichletCharacter _root_.Complex _root_.GRHPack.Finset _root_.Finset _root_.Filter _root_.MeasureTheory _root_.Nat _root_.Finset.Nat _root_.Filter.Nat _root_.Real _root_.ArithmeticFunction.vonMangoldt

variable (d : ℕ) [Fact d.Prime] (M : ℕ)

variable [NeZero M] {d M}

lemma isPolar_primeError (hd : d % 8 = 7) (h : M.Coprime d) : IsPolar (primeError d M ·.exp) fun s ↦
    (∑ ξ, (analyticOrderNatAt (@entireL M _ ξ) s - analyticOrderNatAt (entireL (quadTwist ξ d))
  s : ℂ)) / φ M / (s * (1 - s)) := by
  sorry
end

end GRHPack

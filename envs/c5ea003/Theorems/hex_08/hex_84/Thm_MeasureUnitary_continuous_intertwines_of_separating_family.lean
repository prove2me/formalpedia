-- Prove2me | Theorems.hex_08.hex_84.Thm_MeasureUnitary_continuous_intertwines_of_separating_family
-- name    : MeasureUnitary.continuous_intertwines_of_separating_family
-- status  : Proved
-- author  : @username
-- created : 2026-10-26T11:05:50.04251+00:00
-- url     : https://prove2.me/theorems/088424d7-2fd5-4c30-8c5e-b220071488a1
-- title:
--   Intertwining a separating multiplier family intertwines all continuous multipliers
-- statement:
--   Let $K$ be a second-countable compact Borel space, let $q:\Omega\to K$ and $r:\Psi\to K$ be measurable, and let $E,F$ be complete complex Hilbert spaces. For arbitrary measures $\mu$ and $\nu$, suppose a unitary $U:L^2(\mu;E)\to L^2(\nu;F)$ intertwines multiplication by $c_i\circ q$ and $c_i\circ r$ for a point-separating family $(c_i)\subseteq C(K;\mathbb C)$. Then
--   $$U M_{g\circ q}=M_{g\circ r}U\qquad(g\in C(K;\mathbb C)).$$
--   The source measure spaces need not be compact or finite, and their coefficient fibers may differ.
-- source:
--   Ruijun Wang, Comparisons of benchmark equivalence relations, Theorem 1.5 (formerly MeasureEquivalence.tex, Theorem 1.3); supporting declaration MeasureUnitary.continuous_intertwines_of_separating_family in MeasureCharacterIntertwining.lean, lines 27–49; local source SHA-256 037158ca8e629088b79635bc5ad67fda43b24dbb4b88dd2f14d5d24830eccdf9. Designated upload repository: https://github.com/RayjunWang/Benchmark (no source commit published yet).

import Definitions.hex_5d.hex_f0.Def_BenchmarkOperator20261026_HilbertSequenceTopology
import Definitions.hex_b7.hex_fd.Def_BenchmarkOperator20261026_MeasureCantorDenseFamily
import Definitions.hex_c0.hex_a5.Def_BenchmarkOperator20261026_MeasureCantorTuple
import Definitions.hex_05.hex_20.Def_BenchmarkOperator20261026_MeasureL2Constants
import Definitions.hex_eb.hex_d2.Def_BenchmarkOperator20261026_MeasurePullbackMultipliers
import Definitions.hex_8a.hex_98.Def_BenchmarkOperator20261026_OperatorFreeGroup
import Definitions.hex_2e.hex_63.Def_BenchmarkOperator20261026_OperatorStrongUnitary
import Definitions.hex_76.hex_18.Def_BenchmarkOperator20261026_RestrictedCompatibility
import Definitions.hex_5f.hex_22.Def_BenchmarkOperator20261026_RestrictedDensity
import Definitions.hex_35.hex_e5.Def_BenchmarkOperator20261026_RestrictedFiniteModulus
import Definitions.hex_a5.hex_0c.Def_BenchmarkOperator20261026_RestrictedPhaseFamily
import Definitions.hex_20.hex_6d.Def_BenchmarkOperator20261026_RestrictedProduct
import Definitions.hex_bd.hex_06.Def_BenchmarkOperator20261026_RestrictedStages
import Definitions.hex_e1.hex_12.Def_BenchmarkOperator20261026_SolenoidGroups
import Definitions.hex_7a.hex_51.Def_BenchmarkOperator20261026_SumFiberCoordinates
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Nat.Nth
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

set_option autoImplicit false

namespace MeasurableEquiv
end MeasurableEquiv
namespace MeasureEquivalenceCompactAveraging
end MeasureEquivalenceCompactAveraging
namespace MeasureEquivalenceDenseInvariance
end MeasureEquivalenceDenseInvariance
namespace MeasureEquivalenceDensity
end MeasureEquivalenceDensity
namespace MeasureEquivalenceDensityGraph
end MeasureEquivalenceDensityGraph
namespace MeasureEquivalenceEquidecomposition
end MeasureEquivalenceEquidecomposition
namespace MeasureEquivalenceEquidecomposition.greedyRemainder
end MeasureEquivalenceEquidecomposition.greedyRemainder
namespace MeasureEquivalenceErgodicDecomposition
end MeasureEquivalenceErgodicDecomposition
namespace MeasureEquivalenceHellinger
end MeasureEquivalenceHellinger
namespace MeasureEquivalenceInducedCorners
end MeasureEquivalenceInducedCorners
namespace MeasureEquivalenceInvariantGraph
end MeasureEquivalenceInvariantGraph
namespace MeasureEquivalenceInverseAC
end MeasureEquivalenceInverseAC
namespace MeasureEquivalenceL2Coefficients
end MeasureEquivalenceL2Coefficients
namespace MeasureEquivalenceL2Restriction
end MeasureEquivalenceL2Restriction
namespace MeasureEquivalenceL2Transport
end MeasureEquivalenceL2Transport
namespace MeasureEquivalenceMarkov
end MeasureEquivalenceMarkov
namespace MeasureEquivalenceMarkov.kernelIterate
end MeasureEquivalenceMarkov.kernelIterate
namespace MeasureEquivalenceRNGraph
end MeasureEquivalenceRNGraph
namespace MeasureEquivalenceRNPresentation
end MeasureEquivalenceRNPresentation
namespace MeasureEquivalenceResearch
end MeasureEquivalenceResearch
namespace MeasureEquivalenceRestrictedPhase
end MeasureEquivalenceRestrictedPhase
namespace MeasureEquivalenceRestrictedProduct
end MeasureEquivalenceRestrictedProduct
namespace MeasureEquivalenceRestrictedProduct.CompatibleStages
end MeasureEquivalenceRestrictedProduct.CompatibleStages
namespace MeasureEquivalenceRestrictedProduct.CompatibleStages.mk
end MeasureEquivalenceRestrictedProduct.CompatibleStages.mk
namespace MeasureEquivalenceRestrictedRoots
end MeasureEquivalenceRestrictedRoots
namespace MeasureEquivalenceRigidity
end MeasureEquivalenceRigidity
namespace MeasureEquivalenceRootContinuity
end MeasureEquivalenceRootContinuity
namespace MeasureEquivalenceSharedDensity
end MeasureEquivalenceSharedDensity
namespace MeasureEquivalenceSolenoid
end MeasureEquivalenceSolenoid
namespace MeasureEquivalenceTopology
end MeasureEquivalenceTopology
namespace MeasureEquivalenceZeroSumAffinity
end MeasureEquivalenceZeroSumAffinity
namespace MeasureUnitary
end MeasureUnitary
namespace MeasureUnitary.FiniteBorelSection
end MeasureUnitary.FiniteBorelSection
namespace OperatorCoding
end OperatorCoding
namespace OperatorCoding.operatorUnitaryPair
end OperatorCoding.operatorUnitaryPair
namespace lp
end lp

/-! Genuine unitary intertwiners of a separating continuous family
intertwine every pulled-back continuous multiplier. The two underlying
measure spaces may be arbitrary and have different Hilbert coefficient fibers. -/
open MeasureTheory
namespace MeasureUnitary
end MeasureUnitary
open MeasureUnitary
variable {Ω Ψ K : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K] [SecondCountableTopology K]
  (μ : Measure Ω) (ν : Measure Ψ) (q : Ω → K) (r : Ψ → K) (hq : Measurable q) (hr : Measurable r)
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem MeasureUnitary.continuous_intertwines_of_separating_family {I : Type*}
    (c : I → C(K, ℂ)) (hsep : ∀ x y : K, x ≠ y → ∃ i, c i x ≠ c i y)
    (U : Lp E 2 μ ≃ₗᵢ[ℂ] Lp F 2 ν)
    (hU : ∀ i f, U (pullbackMultiplierL2 μ q hq (c i) f) =
      pullbackMultiplierL2 ν r hr (c i) (U f)) :
    ∀ g f, U (pullbackMultiplierL2 μ q hq g f) = pullbackMultiplierL2 ν r hr g (U f) := by sorry

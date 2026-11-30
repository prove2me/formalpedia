-- Prove2me | Theorems.hex_87.hex_df.Thm_MeasureEquivalenceRestrictedPhase_starAlgHom_eq_of_separating_family
-- name    : MeasureEquivalenceRestrictedPhase.starAlgHom_eq_of_separating_family
-- status  : Proved
-- author  : @username
-- created : 2026-10-26T11:04:49.601997+00:00
-- url     : https://prove2.me/theorems/87dffcca-434a-4a94-89e9-a27123c83285
-- title:
--   Continuous star-algebra maps are determined by a separating family
-- statement:
--   Let $K$ be compact and let $B$ be a Hausdorff topological complex star algebra. Suppose two continuous unital complex star-algebra homomorphisms $\varphi,\psi:C(K;\mathbb C)\to B$ agree on a family $(c_i)$ of continuous functions separating the points of $K$. Then
--   $$\varphi=\psi.$$
--   No completeness or norm structure on $B$ is required. This determines multiplier representations from their explicit character generators.
-- source:
--   Ruijun Wang, Comparisons of benchmark equivalence relations, Theorem 1.5 (formerly MeasureEquivalence.tex, Theorem 1.3); supporting declaration MeasureEquivalenceRestrictedPhase.starAlgHom_eq_of_separating_family in SeparatingMultiplierIntertwining.lean, lines 11–31; local source SHA-256 5a964d5dd33b2c5952435fee1838341dcf7b62bec800bf5ada534912406d7fbb. Designated upload repository: https://github.com/RayjunWang/Benchmark (no source commit published yet).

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
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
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

open MeasureTheory Set Filter
namespace MeasureEquivalenceRestrictedPhase
end MeasureEquivalenceRestrictedPhase
open MeasureEquivalenceRestrictedPhase

theorem MeasureEquivalenceRestrictedPhase.starAlgHom_eq_of_separating_family
    {K B ι : Type*} [TopologicalSpace K] [CompactSpace K]
    [Semiring B] [StarRing B] [Algebra ℂ B]
    [TopologicalSpace B] [T2Space B]
    (φ ψ : C(K, ℂ) →⋆ₐ[ℂ] B) (hφ : Continuous φ) (hψ : Continuous ψ)
    (c : ι → C(K, ℂ))
    (hsep : ∀ x y : K, x ≠ y → ∃ i, c i x ≠ c i y)
    (heq : ∀ i, φ (c i) = ψ (c i)) : φ = ψ := by sorry

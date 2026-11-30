-- Prove2me | solution 1 for MeasureEquivalenceRestrictedPhase.normalizedTranslation_phase_intertwines
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-10-26T11:44:15.098964+00:00
-- url     : https://prove2.me/submissions/b5f0ada4-75f7-49fa-ae8f-0133086c1496

import Definitions.hex_5d.hex_f0.Def_BenchmarkOperator20261026_HilbertSequenceTopology
import Definitions.hex_ba.hex_f5.Def_BenchmarkOperator20261026_InducedCornerTransport
import Definitions.hex_03.hex_95.Def_BenchmarkOperator20261026_InducedCornerUnitary
import Definitions.hex_b7.hex_fd.Def_BenchmarkOperator20261026_MeasureCantorDenseFamily
import Definitions.hex_c0.hex_a5.Def_BenchmarkOperator20261026_MeasureCantorTuple
import Definitions.hex_05.hex_20.Def_BenchmarkOperator20261026_MeasureL2Constants
import Definitions.hex_85.hex_65.Def_BenchmarkOperator20261026_MeasureUnitaryMultipliers
import Definitions.hex_8a.hex_98.Def_BenchmarkOperator20261026_OperatorFreeGroup
import Definitions.hex_2e.hex_63.Def_BenchmarkOperator20261026_OperatorStrongUnitary
import Definitions.hex_1b.hex_41.Def_BenchmarkOperator20261026_RestrictedAction
import Definitions.hex_cb.hex_29.Def_BenchmarkOperator20261026_RestrictedCompactMeasure
import Definitions.hex_76.hex_18.Def_BenchmarkOperator20261026_RestrictedCompatibility
import Definitions.hex_5f.hex_22.Def_BenchmarkOperator20261026_RestrictedDensity
import Definitions.hex_35.hex_e5.Def_BenchmarkOperator20261026_RestrictedFiniteModulus
import Definitions.hex_39.hex_e5.Def_BenchmarkOperator20261026_RestrictedInducedFamily
import Definitions.hex_a5.hex_0c.Def_BenchmarkOperator20261026_RestrictedPhaseFamily
import Definitions.hex_20.hex_6d.Def_BenchmarkOperator20261026_RestrictedProduct
import Definitions.hex_bd.hex_06.Def_BenchmarkOperator20261026_RestrictedStages
import Definitions.hex_e6.hex_3d.Def_BenchmarkOperator20261026_RestrictedTranslatedCorner
import Definitions.hex_f2.hex_d4.Def_BenchmarkOperator20261026_RestrictedTranslationIntertwining
import Definitions.hex_e1.hex_12.Def_BenchmarkOperator20261026_SolenoidGroups
import Definitions.hex_7a.hex_51.Def_BenchmarkOperator20261026_SumFiberCoordinates
import Definitions.hex_44.hex_9b.Def_BenchmarkOperator20261026_VectorSpectralState
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Lattice
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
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

-- Preserved source skeleton: InducedCornerUnitary
section
/-! Actual multiplication and group-shift unitaries on the induced L2
corner modules, and their simultaneous intertwining for equal finite mass. -/

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal

namespace MeasureEquivalenceInducedCorners

open MeasureEquivalenceEquidecomposition MeasureUnitary

noncomputable section

variable {G Z : Type*} [Group G] [Countable G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace Z] [MulAction G Z] [MeasurableConstSMul G Z]
    (μ : Measure Z) [SigmaFinite μ]



omit [SigmaFinite μ] in
theorem inducedPhaseUnitary_coe (A : Set Z) (f : Z → ℂ) (hf : Measurable f)
    (hnorm : ∀ z, ‖f z‖ = 1) (u : Lp ℂ 2 (cornerMeasure (G := G) μ A)) :
    inducedPhaseUnitary μ A f hf hnorm u =ᵐ[cornerMeasure (G := G) μ A]
      (fun p => f (orbitPoint p) • u p) :=
  phaseMap_coe (cornerMeasure (G := G) μ A) (fun p => f (orbitPoint p))
    (hf.comp orbitPoint_measurable) (fun p => hnorm (orbitPoint p)) u











variable (hmp : ∀ g : G, MeasurePreserving (fun z : Z => g • z) μ μ)



end
end MeasureEquivalenceInducedCorners

end

-- Preserved source skeleton: RestrictedTranslatedCorner
section
/-! The exact translated finite corner and the measure-preserving map
to the scalar multiple dictated by the restricted-product modulus. -/

open MeasureTheory Filter Set
open scoped ENNReal NNReal

set_option maxHeartbeats 1000000

noncomputable section

namespace MeasureEquivalenceRestrictedPhase

open MeasureUnitary MeasureEquivalenceSolenoid MeasureEquivalenceRestrictedProduct
  MeasureEquivalenceInducedCorners MeasureEquivalenceEquidecomposition



















theorem translatedCorner_quasiMeasurePreserving (h : RealSequences)
    (hs : Summable (fun n => |h n|)) :
    Measure.QuasiMeasurePreserving (translatedCornerEquiv h)
      (cornerMeasure (G := RationalGroup) restrictedProductMeasure (translatedCorner h))
      (cornerMeasure (G := RationalGroup) restrictedProductMeasure (stageSet 0)) := by
  refine ⟨(translatedCornerEquiv h).measurable, ?_⟩
  rw [(translatedCorner_preserving h hs).map_eq]
  exact Measure.smul_absolutelyContinuous





end MeasureEquivalenceRestrictedPhase

end

-- Preserved source skeleton: RestrictedTranslationIntertwining
section
/-! A scalar-normalized translation intertwines the actual phase and
index-shift generators on the translated corner. -/

open MeasureTheory Filter Set
open scoped ENNReal NNReal

set_option maxHeartbeats 1000000

noncomputable section

namespace MeasureEquivalenceRestrictedPhase

open MeasureUnitary MeasureEquivalenceSolenoid MeasureEquivalenceRestrictedProduct
  MeasureEquivalenceInducedCorners



theorem translatedCorner_ambientPhase (h : RealSequences) (k : CompactSequences)
    (i : CharacterIndex) (p : RealSequences × RationalGroup) :
    ambientPhase k i (orbitPoint (translatedCornerEquiv h p)) =
      ambientPhase (k + sequenceEmbedding h) i (orbitPoint p) := by
  change character i (k + sequenceEmbedding (p.1 + h +
    rationalRealShift (Multiplicative.toAdd p.2 : rationalZeroSumGroup))) =
    character i (k + sequenceEmbedding h + sequenceEmbedding (p.1 +
      rationalRealShift (Multiplicative.toAdd p.2 : rationalZeroSumGroup)))
  simp only [map_add]
  congr 1
  abel





end MeasureEquivalenceRestrictedPhase

end

/-! A scalar-normalized translation intertwines the actual phase and
index-shift generators on the translated corner. -/
open MeasureTheory Filter Set
open scoped ENNReal NNReal
set_option maxHeartbeats 1000000
namespace MeasureEquivalenceRestrictedPhase
end MeasureEquivalenceRestrictedPhase
open MeasureEquivalenceRestrictedPhase
open MeasureUnitary MeasureEquivalenceSolenoid MeasureEquivalenceRestrictedProduct
  MeasureEquivalenceInducedCorners

theorem solution (h : RealSequences)
    (hs : Summable (fun n => |h n|))
    (V : InducedHilbert ≃ₗᵢ[ℂ] TranslatedHilbert h) (a : ℝ)
    (hV : ∀ u : InducedHilbert,
      V u =ᵐ[cornerMeasure (G := RationalGroup) restrictedProductMeasure (translatedCorner h)]
        fun p => a • u (translatedCornerEquiv h p))
    (k : CompactSequences) (i : CharacterIndex) (u : InducedHilbert) :
    V (inducedFamilyPhase k i u) =
      inducedPhaseUnitary restrictedProductMeasure (translatedCorner h)
        (ambientPhase (k + sequenceEmbedding h) i) (ambientPhase_measurable _ _)
          (ambientPhase_norm _ _) (V u) := by
  apply Lp.ext
  filter_upwards [hV (inducedFamilyPhase k i u),
    (translatedCorner_quasiMeasurePreserving h hs).ae
      (inducedPhaseUnitary_coe restrictedProductMeasure (stageSet 0)
        (ambientPhase k i) (ambientPhase_measurable _ _) (ambientPhase_norm _ _) u),
    inducedPhaseUnitary_coe restrictedProductMeasure (translatedCorner h)
      (ambientPhase (k + sequenceEmbedding h) i) (ambientPhase_measurable _ _)
        (ambientPhase_norm _ _) (V u), hV u] with p hleft hinside hright hVp
  rw [hleft, hright, hVp]
  calc
    a • (inducedFamilyPhase k i u) (translatedCornerEquiv h p) =
        a • (ambientPhase k i (orbitPoint (translatedCornerEquiv h p)) • u (translatedCornerEquiv h p)) :=
      congrArg (fun z : ℂ => a • z) hinside
    _ = _ := by
      rw [translatedCorner_ambientPhase]
      exact smul_comm _ _ _

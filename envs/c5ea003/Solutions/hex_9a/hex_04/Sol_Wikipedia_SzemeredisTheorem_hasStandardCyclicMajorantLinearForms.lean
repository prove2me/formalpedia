-- Prove2me | solution 1 for Wikipedia.SzemeredisTheorem.hasStandardCyclicMajorantLinearForms
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-14T12:19:12.405649+00:00
-- url     : https://prove2.me/submissions/8e152086-3fcb-4575-b32d-fa8435516c4f

/- Mechanically transplanted from https://github.com/plby/lean-proofs.git at 8822f7ddef30fadbd92e1c6ab4ed897af356af5e. Original scopes and proof bytes are oracle-derived. -/
import Definitions.hex_47.hex_70.Def_GreenTaoPort_Wikipedia_GreenTao_ArithmeticProgression_Basic
import Definitions.hex_cb.hex_72.Def_GreenTaoPort_Wikipedia_GreenTao_Assembly
import Definitions.hex_c5.hex_25.Def_GreenTaoPort_Wikipedia_GreenTao_CofinalPrimeModulusAssembly
import Definitions.hex_24.hex_56.Def_GreenTaoPort_Wikipedia_GreenTao_FinalTransferenceAssembly
import Definitions.hex_bb.hex_d8.Def_GreenTaoPort_Wikipedia_GreenTao_LinearForms_Condition
import Definitions.hex_0d.hex_77.Def_GreenTaoPort_Wikipedia_GreenTao_LinearForms_Geometry
import Definitions.hex_15.hex_81.Def_GreenTaoPort_Wikipedia_GreenTao_LinearForms_Independence
import Definitions.hex_08.hex_2d.Def_GreenTaoPort_Wikipedia_GreenTao_Parameters
import Definitions.hex_a5.hex_c7.Def_GreenTaoPort_Wikipedia_GreenTao_Primes_Chebyshev
import Definitions.hex_0c.hex_66.Def_GreenTaoPort_Wikipedia_GreenTao_Primes_ReducedResidues
import Definitions.hex_d9.hex_85.Def_GreenTaoPort_Wikipedia_GreenTao_Primes_WTrick
import Definitions.hex_0f.hex_9d.Def_GreenTaoPort_Wikipedia_GreenTao_Primes_WTrickDensity
import Definitions.hex_9c.hex_f6.Def_GreenTaoPort_Wikipedia_GreenTao_ReducedResidueCofinalTransference
import Definitions.hex_3a.hex_45.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCanonicalCarryAverageInterior
import Definitions.hex_62.hex_e2.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCanonicalCarryBoundaryBound
import Definitions.hex_59.hex_b1.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCanonicalCarryCellDiscrepancy
import Definitions.hex_4e.hex_c5.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCanonicalCarryCellPartition
import Definitions.hex_77.hex_1c.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCanonicalCarryEulerBridge
import Definitions.hex_3c.hex_6c.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCanonicalCarryFourierNormalization
import Definitions.hex_e5.hex_51.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCanonicalCompleteMainTermBridge
import Definitions.hex_5b.hex_9e.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCanonicalCyclicBoundaryLimit
import Definitions.hex_da.hex_53.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCanonicalDivisorExpansion
import Definitions.hex_e8.hex_b4.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCanonicalDivisorIntegralCancellation
import Definitions.hex_2d.hex_b4.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCanonicalDivisorRankinTruncation
import Definitions.hex_9f.hex_0f.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCanonicalDivisorTruncation
import Definitions.hex_34.hex_36.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCanonicalEulerCompletion
import Definitions.hex_8e.hex_aa.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCanonicalEulerCompletionTail
import Definitions.hex_89.hex_6b.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryBlockBoundary
import Definitions.hex_d7.hex_35.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryBlockEulerBridge
import Definitions.hex_b9.hex_50.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryDivisorExpansion
import Definitions.hex_7b.hex_a1.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryEulerTail
import Definitions.hex_3f.hex_5d.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryFourierBridge
import Definitions.hex_3d.hex_cd.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryFourierEulerNormalization
import Definitions.hex_71.hex_ac.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryFourierTailBound
import Definitions.hex_67.hex_2a.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryFourierTailPolylog
import Definitions.hex_89.hex_b3.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCarryHarmonicLcmEulerBound
import Definitions.hex_dc.hex_9f.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CFZCongruenceBoundary
import Definitions.hex_18.hex_b7.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_ComplexEulerProductComparison
import Definitions.hex_9c.hex_73.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_ComplexLocalFactorControl
import Definitions.hex_7b.hex_70.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_ComplexZetaModelComparison
import Definitions.hex_fc.hex_a3.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CongruenceAverage
import Definitions.hex_40.hex_ab.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CutoffNormalizerIntegral
import Definitions.hex_e6.hex_8d.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_CutoffNormalizerProduct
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
import Definitions.hex_dc.hex_8d.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_PrimeHarmonicProductBound
import Definitions.hex_22.hex_31.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothCutoff
import Definitions.hex_5e.hex_8f.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothCutoffFourier
import Definitions.hex_eb.hex_e3.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothCutoffFourierProductTail
import Definitions.hex_15.hex_54.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothCutoffFourierTail
import Definitions.hex_62.hex_2c.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_SmoothMajorant
import Definitions.hex_e8.hex_21.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_TruncatedDivisorSum
import Definitions.hex_ea.hex_be.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_UnrestrictedPrimeSupportEulerSeries
import Definitions.hex_6e.hex_49.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_WTrickedEulerCorrection
import Definitions.hex_80.hex_33.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_WTrickedEulerCorrectionLimit
import Definitions.hex_7e.hex_1b.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_WTrickedGoodPrime
import Definitions.hex_c2.hex_60.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_WTrickedLocalFactors
import Definitions.hex_f9.hex_75.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_ZetaEulerProductIdentification
import Definitions.hex_7f.hex_76.Def_GreenTaoPort_Wikipedia_GreenTao_Sieve_ZetaNearOne
import Definitions.hex_72.hex_d6.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_BoxNorm
import Definitions.hex_a1.hex_4e.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_ConvolutionClosure
import Definitions.hex_46.hex_8a.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_ConvolutionMoments
import Definitions.hex_5d.hex_ab.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_Densification
import Definitions.hex_ae.hex_1f.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_FaceMoments
import Definitions.hex_ea.hex_26.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_GeneralRelativeSimplexStep
import Definitions.hex_95.hex_03.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_ProjectedFaceCutClosure
import Definitions.hex_91.hex_52.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_ProjectedMajorantExpansion
import Definitions.hex_ac.hex_c7.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_RecursiveRelativeSimplex
import Definitions.hex_9c.hex_2e.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_RelativeCountingCertificate
import Definitions.hex_55.hex_f9.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_RelativeCountingDecoder
import Definitions.hex_08.hex_3c.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_RelativeCountingDecoderStep
import Definitions.hex_50.hex_93.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_RelativeCountingDecoderTerminal
import Definitions.hex_02.hex_84.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_RelativeCountingErrorSchedule
import Definitions.hex_72.hex_c7.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_RelativeCountingHeterogeneousMask
import Definitions.hex_b5.hex_54.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_RelativeCountingInduction
import Definitions.hex_fe.hex_35.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_RelativeCountingParameterSelection
import Definitions.hex_38.hex_ee.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_RelativeSimplexComparison
import Definitions.hex_53.hex_ae.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_RelativeSimplexIteration
import Definitions.hex_dc.hex_75.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_RelativeSzemeredi
import Definitions.hex_bd.hex_01.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_StrongLinearForms
import Definitions.hex_58.hex_65.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_WeightedStrongLinearForms
import Definitions.hex_67.hex_18.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_WeightedStrongLinearFormsCS
import Definitions.hex_2c.hex_03.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_ArithmeticProgression_Count
import Definitions.hex_f5.hex_9d.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_ArithmeticProgression_CountExtraction
import Definitions.hex_fb.hex_12.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_ArithmeticProgression_ShortInterval
import Definitions.hex_70.hex_1a.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Finite_Mean
import Definitions.hex_c8.hex_be.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_APCorrespondence
import Definitions.hex_83.hex_f2.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_APRemoval
import Definitions.hex_f3.hex_72.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_AdaptiveCoarseTargetRegularity
import Definitions.hex_d5.hex_a0.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_BoundaryBernoulli
import Definitions.hex_14.hex_9b.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_CoarseAtomBridge
import Definitions.hex_aa.hex_04.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_CoarseConfigurationCounting
import Definitions.hex_52.hex_74.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_CoarseTargetRegularity
import Definitions.hex_ec.hex_19.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_ConditionalAverage
import Definitions.hex_a0.hex_cd.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_Energy
import Definitions.hex_33.hex_0f.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_FacePartition
import Definitions.hex_4a.hex_7a.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_FullOrderedRegularity
import Definitions.hex_c8.hex_bd.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_GrowthFunctionRegularity
import Definitions.hex_ed.hex_a8.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_HypergraphBundleConfigurationBridge
import Definitions.hex_18.hex_bb.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_HypergraphBundleConfigurationStep
import Definitions.hex_42.hex_c0.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_HypergraphBundleCounting
import Definitions.hex_c5.hex_91.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_HypergraphBundleDuplication
import Definitions.hex_eb.hex_8e.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_HypergraphBundleFiltration
import Definitions.hex_b7.hex_1a.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_HypergraphBundleFrozenCut
import Definitions.hex_98.hex_6c.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_HypergraphBundleFrozenUniformity
import Definitions.hex_23.hex_fc.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_HypergraphBundleGeneralizedCounting
import Definitions.hex_62.hex_d5.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_HypergraphBundleIndicatorDuplication
import Definitions.hex_35.hex_dc.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_HypergraphBundleRelativeCounting
import Definitions.hex_6c.hex_f8.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_HypergraphBundleSourceGoodnessBridge
import Definitions.hex_1f.hex_da.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_OrderedAtomEnergy
import Definitions.hex_2c.hex_4e.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_OrderedBoundaryPartition
import Definitions.hex_1d.hex_88.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_OrderedConfigurationCounting
import Definitions.hex_82.hex_6a.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_OrderedFullBoundary
import Definitions.hex_dd.hex_91.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_OrderedGoodAtoms
import Definitions.hex_ab.hex_18.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_OrderedPattern
import Definitions.hex_95.hex_19.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_OrderedPatternPartition
import Definitions.hex_70.hex_22.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_OrderedRemoval
import Definitions.hex_8a.hex_08.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_OrderedRemovalParameters
import Definitions.hex_00.hex_7f.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_OrderedRemovalTheorem
import Definitions.hex_8d.hex_a2.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_OrderedSimplexBridge
import Definitions.hex_c8.hex_f6.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_PreliminaryOrderedRegularity
import Definitions.hex_77.hex_56.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_RankwiseBundleEnvelopeSelection
import Definitions.hex_a5.hex_3d.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_Regularity
import Definitions.hex_84.hex_29.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_Removal
import Definitions.hex_1e.hex_6f.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_Simplex
import Definitions.hex_15.hex_d7.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_SourceFullBundleRemovalAssembly
import Definitions.hex_49.hex_de.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_SourceFullBundleRemovalParameters
import Definitions.hex_88.hex_b4.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_SourceFullCoarseTargetRegularity
import Definitions.hex_ab.hex_0f.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_SourceFullGoodAtoms
import Definitions.hex_e0.hex_27.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_SourceFullOrderedRemoval
import Definitions.hex_0f.hex_67.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_StrongOrderedComplexRegularity
import Definitions.hex_c5.hex_1d.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_TowerDominatingGrowth
import Definitions.hex_41.hex_19.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_Unweighted
import Definitions.hex_77.hex_15.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_WeakCounting
import Definitions.hex_f0.hex_d3.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_WeakRegularity
import Definitions.hex_e0.hex_b5.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_LinearForms_Basic
import Definitions.hex_92.hex_34.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Statement
import Definitions.hex_ab.hex_87.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Szemeredi_Weighted
import Definitions.hex_4a.hex_19.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Transference_APCut
import Definitions.hex_eb.hex_8c.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Transference_BooleanCutReduction
import Definitions.hex_12.hex_ed.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Transference_CutDiscrepancy
import Definitions.hex_8a.hex_75.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Transference_CutTransport
import Definitions.hex_6d.hex_89.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Transference_DenseModel
import Definitions.hex_86.hex_f7.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Transference_GeneralizedConvolution
import Definitions.hex_b0.hex_38.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Transference_PolynomialApproximation
import Definitions.hex_4c.hex_0e.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Transference_SimplexCounting
import Definitions.hex_b3.hex_ef.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Transference_SimplexTelescoping
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.Group.Indicator
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.LiminfLimsup
import Mathlib.Order.Partition.Finpartition
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Field
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Theorems.hex_73.hex_c3.Thm_Wikipedia_SzemeredisTheorem_SmoothSieveCutoff_norm_selectedCFZCanonicalCompleteEulerScaledIntegrand_sub_baseline_le
import Theorems.hex_fd.hex_14.Thm_Wikipedia_SzemeredisTheorem_SmoothSieveCutoff_norm_selectedCFZCanonicalEulerFourierMainTerm_sub_one_le_of_interior
import Theorems.hex_cc.hex_74.Thm_Wikipedia_SzemeredisTheorem_SmoothSieveCutoff_tendsto_norm_cyclicMajorant_sub_canonicalEulerFourierMainTerm_sieveLevel
import Theorems.hex_cc.hex_bc.Thm_Wikipedia_SzemeredisTheorem_SmoothSieveCutoff_tendsto_norm_integral_selectedCFZCanonicalArchimedeanBaseline_compl_sqrt_log
import Theorems.hex_44.hex_a6.Thm_Wikipedia_SzemeredisTheorem_SmoothSieveCutoff_tendsto_selectedCFZCanonicalCompleteEulerScaledTailNorm_sqrt_log
import Theorems.hex_6a.hex_dd.Thm_Wikipedia_SzemeredisTheorem_eventually_reducedResidues_hasLinearFormsCondition_of_eventually_complex_triangle_error_le
import Theorems.hex_9d.hex_33.Thm_Wikipedia_SzemeredisTheorem_eventually_uniform_selectedCFZFiniteFourierCorrection_sieveLevel
import Theorems.hex_79.hex_d6.Thm_Wikipedia_SzemeredisTheorem_exists_uniform_cutoff_selectedCFZCanonicalCarryLargePrimeEulerCorrection_close_one

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

section




/-!
# Quantitative parameters for the Green--Tao argument

This file fixes deliberately coarse constants for the sieve and
transference layers.  The important feature is their dependency order:
`maxAPForms`, `sieveExponent`, and `primeScale` depend only on the
progression length (and the fixed smooth-cutoff normalizer), while
`sieveLevel` is the first parameter that depends on the cyclic modulus.
-/

namespace Wikipedia.SzemeredisTheorem

open Filter Real













theorem maxAPForms_pos {k : ℕ} (hk : 3 ≤ k) :
    0 < maxAPForms k := by
  exact Nat.mul_pos (by omega) (pow_pos (by norm_num) _)

theorem sieveExponent_pos {k : ℕ} (hk : 3 ≤ k) :
    0 < sieveExponent k := by
  rw [sieveExponent]
  apply inv_pos.mpr
  exact_mod_cast
    Nat.mul_pos (by norm_num) (maxAPForms_pos hk)





















/-- The sieve level tends to infinity for every progression length in the
nontrivial range. -/
theorem tendsto_sieveLevel_atTop {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (sieveLevel k) atTop atTop := by
  change Tendsto
    (fun N : ℕ ↦ ⌊(N : ℝ) ^ sieveExponent k⌋₊)
    atTop atTop
  simpa [Function.comp_def] using
    tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop (sieveExponent_pos hk)).comp
        tendsto_natCast_atTop_atTop)







end Wikipedia.SzemeredisTheorem

end

section





namespace Wikipedia.SzemeredisTheorem

open Finset



@[simp]
theorem mem_reducedResidues {W b : ℕ} :
    b ∈ reducedResidues W ↔ b < W ∧ W.Coprime b := by
  simp [reducedResidues]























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
# Small-prime local factors for W-tricked affine forms

If `ψ` is an integer affine form, the affine form occurring after the
`W`-trick is

`x ↦ W * ψ(x) + b`.

At a prime `p ∣ W` this form is identically `b` modulo `p`.  When `b` is a
reduced residue modulo `W`, it is therefore nowhere zero modulo `p`.  This
makes every small-prime avoidance factor, including the complex factor
produced by paired Fourier inversion, exactly one.
-/

namespace Wikipedia.SzemeredisTheorem

open scoped BigOperators



@[simp]
theorem wTrickedAffineForm_constant {ι : Type*}
    (W b : ℕ) (ψ : AffineForm ι ℤ) :
    (wTrickedAffineForm W b ψ).constant =
      (W : ℤ) * ψ.constant + b :=
  rfl

@[simp]
theorem wTrickedAffineForm_coefficient {ι : Type*}
    (W b : ℕ) (ψ : AffineForm ι ℤ) (i : ι) :
    (wTrickedAffineForm W b ψ).coefficient i =
      (W : ℤ) * ψ.coefficient i :=
  rfl



























end Wikipedia.SzemeredisTheorem

end
/-!
# The standard cyclic Selberg majorant satisfies the linear-forms condition

This file closes the smooth-sieve input to Green--Tao transference.  Given
a requested error, the primorial cutoff is chosen first so that it covers
the canonical exceptional primes and the uniform arbitrary-carry
large-prime Euler tail.  Only after fixing that cutoff does the cyclic
modulus tend to infinity.

The finite Fourier correction is uniform on the growing box

`T = sqrt (log (sieveLevel k (M + 1)))`.

The complete canonical main term is compared with one through the
baseline-relative interior estimate and the two complementary Fourier
tails.  The cyclic boundary is then added by a final triangle inequality,
followed by finite intersection over the reduced residues and Boolean
selected exponents.
-/
open Wikipedia.SzemeredisTheorem
open Filter MeasureTheory Topology
open scoped BigOperators

open Wikipedia.SzemeredisTheorem in
/-- The standard smooth cyclic Selberg majorant satisfies the exact
linear-forms interface consumed by final Green--Tao transference. -/
theorem solution :
    HasStandardCyclicMajorantLinearForms := by
  classical
  intro k hk η hη
  let χ := standardSmoothSieveCutoff
  let baselineMass : LinearFormsExponent k → ℝ :=
    fun e =>
      ∫ tu :
          (SelectedCFZFormIndex e → ℝ) ×
            (SelectedCFZFormIndex e → ℝ),
        ‖χ.selectedCFZCanonicalArchimedeanBaseline e tu‖
        ∂(volume.prod volume)
  let baselineMassBound : ℝ :=
    1 + ∑ e : LinearFormsExponent k, baselineMass e
  have hmassNonneg :
      ∀ e : LinearFormsExponent k, 0 ≤ baselineMass e := by
    intro e
    dsimp [baselineMass]
    exact integral_nonneg fun _tu => norm_nonneg _
  have hmassBoundPos : 0 < baselineMassBound := by
    have hsum :
        0 ≤ ∑ e : LinearFormsExponent k, baselineMass e :=
      Finset.sum_nonneg fun e _he => hmassNonneg e
    dsimp [baselineMassBound]
    linarith
  have hmassLe :
      ∀ e : LinearFormsExponent k,
        baselineMass e ≤ baselineMassBound := by
    intro e
    have hsingle :
        baselineMass e ≤
          ∑ e' : LinearFormsExponent k, baselineMass e' := by
      exact
        Finset.single_le_sum
          (fun e' _he' => hmassNonneg e')
          (Finset.mem_univ e)
    dsimp [baselineMassBound]
    linarith
  let correctionError : ℝ :=
    η / (18 * baselineMassBound + η)
  have hdenominator :
      0 < 18 * baselineMassBound + η := by
    nlinarith
  have hcorrectionError :
      0 < correctionError := by
    exact div_pos hη hdenominator
  have hcorrectionErrorNonneg :
      0 ≤ correctionError :=
    hcorrectionError.le
  have hcorrectionErrorLeOne :
      correctionError ≤ 1 := by
    dsimp [correctionError]
    exact
      (div_le_one hdenominator).2
        (by nlinarith [hmassBoundPos])
  let interiorError : ℝ :=
    correctionError + correctionError +
      correctionError * correctionError
  have hcorrectionSquare :
      correctionError * correctionError ≤ correctionError := by
    have hproduct :
        0 ≤ correctionError * (1 - correctionError) :=
      mul_nonneg hcorrectionErrorNonneg
        (sub_nonneg.mpr hcorrectionErrorLeOne)
    nlinarith
  have hinteriorErrorNonneg :
      0 ≤ interiorError := by
    dsimp [interiorError]
    positivity
  have hinteriorErrorLe :
      interiorError ≤ 3 * correctionError := by
    dsimp [interiorError]
    nlinarith
  have hthreeCorrectionMass :
      3 * correctionError * baselineMassBound ≤ η / 6 := by
    have hnumerator :
        18 * η * baselineMassBound ≤
          η * (18 * baselineMassBound + η) := by
      nlinarith [sq_nonneg η]
    have hquotient :
        (18 * η * baselineMassBound) /
              (18 * baselineMassBound + η) ≤
            η :=
      (div_le_iff₀ hdenominator).2 hnumerator
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
    calc
      3 * correctionError * baselineMassBound * 6 =
          (18 * η * baselineMassBound) /
            (18 * baselineMassBound + η) := by
        dsimp [correctionError]
        ring
      _ ≤ η := hquotient
  have hinteriorMass :
      ∀ e : LinearFormsExponent k,
        interiorError * baselineMass e ≤ η / 6 := by
    intro e
    calc
      interiorError * baselineMass e ≤
          (3 * correctionError) * baselineMass e :=
        mul_le_mul_of_nonneg_right
          hinteriorErrorLe (hmassNonneg e)
      _ ≤
          3 * correctionError * baselineMassBound :=
        mul_le_mul_of_nonneg_left
          (hmassLe e)
          (mul_nonneg (by norm_num) hcorrectionErrorNonneg)
      _ ≤ η / 6 := hthreeCorrectionMass
  have hkTwo : 2 ≤ k := by omega
  obtain ⟨largePrimeCutoff, hlargePrime⟩ :=
    exists_uniform_cutoff_selectedCFZCanonicalCarryLargePrimeEulerCorrection_close_one
      hkTwo hcorrectionError
  let w : ℕ :=
    max 2
      (max
        (wTrickedCFZComplexExceptionalBound k)
        largePrimeCutoff)
  have hwTwo : 2 ≤ w := by
    exact le_max_left _ _
  have hwCanonical :
      wTrickedCFZComplexExceptionalBound k ≤ w := by
    exact
      (le_max_left
        (wTrickedCFZComplexExceptionalBound k)
        largePrimeCutoff).trans
        (le_max_right 2 _)
  have hwLarge : largePrimeCutoff ≤ w := by
    exact
      (le_max_right
        (wTrickedCFZComplexExceptionalBound k)
        largePrimeCutoff).trans
        (le_max_right 2 _)
  have hwExceptional :
      exceptionalPrimeBound
          (fun q : CFZFormIndex k => cfzAffineForm q) ≤ w := by
    exact
      (le_max_left
        (exceptionalPrimeBound
          (fun q : CFZFormIndex k => cfzAffineForm q))
        (complexZetaModelNonzeroCutoff
          (Fintype.card (CFZFormIndex k)))).trans
        hwCanonical
  let Nseq : ℕ → ℕ := fun M => M + 1
  let Rseq : ℕ → ℕ :=
    fun M => sieveLevel k (M + 1)
  have hRseq : Tendsto Rseq atTop atTop := by
    exact
      (tendsto_sieveLevel_atTop hk).comp
        (tendsto_add_atTop_nat 1)
  have hRtwo :
      ∀ᶠ M : ℕ in atTop, 2 ≤ Rseq M :=
    hRseq.eventually (eventually_ge_atTop 2)
  have hfiniteN :=
    eventually_uniform_selectedCFZFiniteFourierCorrection_sieveLevel
      hk hwCanonical hcorrectionError
  have hfinite :
      ∀ᶠ M : ℕ in atTop,
        ∀ e : LinearFormsExponent k,
          ∀ tu ∈
              SmoothSieveCutoff.selectedCFZPairedFourierBox e
                (Real.sqrt (Real.log (Rseq M))),
            ‖selectedCFZCanonicalCommonFiniteCorrection
                  (Rseq M) w tu.1 tu.2 -
                1‖ < correctionError := by
    have hshift :=
      (tendsto_add_atTop_nat 1).eventually hfiniteN
    simpa only [Rseq, Nseq,
      selectedCFZCanonicalCommonFiniteCorrection] using hshift
  refine ⟨w, hwExceptional, ?_⟩
  let ν :
      (M : ℕ) → ℕ → ZMod (M + 1) → ℝ :=
    fun M b =>
      χ.cyclicMajorant
        (sieveLevel k (M + 1))
        (primorial w) b
  let canonicalMainTerm :
      ℕ → ℕ → LinearFormsExponent k → ℂ :=
    fun M b e =>
      letI : NeZero (M + 1) := ⟨Nat.succ_ne_zero M⟩
      χ.selectedCFZCanonicalEulerFourierMainTerm
        (N := M + 1)
        (sieveLevel k (M + 1))
        (primorial w) b e
  have hcyclic :
      ∀ b, b ∈ reducedResidues (primorial w) →
        ∀ e : LinearFormsExponent k,
          ∀ᶠ M : ℕ in atTop,
            ‖(mean
                  (linearFormsProduct k (M + 1)
                    (ν M b) e) : ℂ) -
                canonicalMainTerm M b e‖ ≤ η / 2 := by
    intro b hb e
    have hcoprime :
        (primorial w).Coprime b :=
      (mem_reducedResidues.mp hb).2
    have hprimorialTwo : 2 ≤ primorial w := by
      simpa using primorial_mono hwTwo
    have hbPos : 0 < b := by
      apply Nat.pos_of_ne_zero
      intro hbZero
      subst b
      have hprimorialOne : primorial w = 1 := by
        simpa using hcoprime
      omega
    have hboundary :=
      χ.tendsto_norm_cyclicMajorant_sub_canonicalEulerFourierMainTerm_sieveLevel
        (w := w) hk hbPos e
    have hclose :=
      (Metric.tendsto_nhds.mp hboundary)
        (η / 2) (half_pos hη)
    filter_upwards [hclose] with M hM
    have hM' :
        |‖(mean
              (linearFormsProduct k (M + 1)
                (χ.cyclicMajorant
                  (sieveLevel k (M + 1))
                  (primorial w) b) e) : ℂ) -
            χ.selectedCFZCanonicalEulerFourierMainTerm
              (N := M + 1)
              (sieveLevel k (M + 1))
              (primorial w) b e‖| < η / 2 := by
      simpa only [Real.dist_eq, sub_zero] using hM
    simpa only [ν, canonicalMainTerm,
      abs_of_nonneg (norm_nonneg _)] using hM'.le
  have hmainTerm :
      ∀ b, b ∈ reducedResidues (primorial w) →
        ∀ e : LinearFormsExponent k,
          ∀ᶠ M : ℕ in atTop,
            ‖canonicalMainTerm M b e - 1‖ ≤ η / 2 := by
    intro b hb e
    have hcoprime :
        (primorial w).Coprime b :=
      (mem_reducedResidues.mp hb).2
    have hcomplete :=
      χ.tendsto_selectedCFZCanonicalCompleteEulerScaledTailNorm_sqrt_log
        hkTwo
        Nseq (fun _M => w) (fun _M => b) Rseq
        (fun M => Nat.succ_ne_zero M)
        (fun _M => hwExceptional)
        (fun _M => hcoprime)
        hRseq e
    have hcompleteClose :
        ∀ᶠ M : ℕ in atTop,
          χ.selectedCFZCanonicalCompleteEulerScaledTailNorm
              (N := Nseq M) w b (Rseq M) e
              (Real.sqrt (Real.log (Rseq M))) ≤
            η / 6 := by
      have hclose :=
        (Metric.tendsto_nhds.mp hcomplete)
          (η / 6) (by positivity)
      filter_upwards [hclose] with M hM
      have hM' :
          |χ.selectedCFZCanonicalCompleteEulerScaledTailNorm
              (N := Nseq M) w b (Rseq M) e
              (Real.sqrt (Real.log (Rseq M)))| < η / 6 := by
        simpa only [Real.dist_eq, sub_zero] using hM
      exact (le_abs_self _).trans hM'.le
    have hbaseline :=
      χ.tendsto_norm_integral_selectedCFZCanonicalArchimedeanBaseline_compl_sqrt_log
        Rseq hRseq e
    have hbaselineClose :
        ∀ᶠ M : ℕ in atTop,
          ‖∫ tu in
              (SmoothSieveCutoff.selectedCFZPairedFourierBox e
                (Real.sqrt (Real.log (Rseq M))))ᶜ,
            χ.selectedCFZCanonicalArchimedeanBaseline e tu
            ∂(volume.prod volume)‖ ≤
          η / 6 := by
      have hclose :=
        (Metric.tendsto_nhds.mp hbaseline)
          (η / 6) (by positivity)
      filter_upwards [hclose] with M hM
      have hM' :
          |‖∫ tu in
              (SmoothSieveCutoff.selectedCFZPairedFourierBox e
                (Real.sqrt (Real.log (Rseq M))))ᶜ,
            χ.selectedCFZCanonicalArchimedeanBaseline e tu
            ∂(volume.prod volume)‖| < η / 6 := by
        simpa only [Real.dist_eq, sub_zero] using hM
      simpa only [abs_of_nonneg (norm_nonneg _)] using hM'.le
    filter_upwards
        [hRtwo, hfinite, hcompleteClose, hbaselineClose] with
      M hRM hfiniteM hcompleteM hbaselineM
    let : NeZero (Nseq M) := ⟨Nat.succ_ne_zero M⟩
    have hinterior :
        ∀ tu ∈
            SmoothSieveCutoff.selectedCFZPairedFourierBox e
              (Real.sqrt (Real.log (Rseq M))),
          ‖χ.selectedCFZCanonicalCompleteEulerScaledIntegrand
                (N := Nseq M) w b (Rseq M) e tu -
              χ.selectedCFZCanonicalArchimedeanBaseline e tu‖ ≤
            interiorError *
              ‖χ.selectedCFZCanonicalArchimedeanBaseline e tu‖ := by
      intro tu htu
      apply
        χ.norm_selectedCFZCanonicalCompleteEulerScaledIntegrand_sub_baseline_le
          hkTwo w b (Rseq M) hwCanonical hcoprime e tu hRM
          hcorrectionErrorNonneg hcorrectionErrorNonneg
      · exact
          (by
            simpa only [
              selectedCFZCanonicalCommonFiniteCorrection] using
              (hfiniteM e tu htu).le)
      · intro carry
        exact
          (hlargePrime
            (selectedCFZCanonicalCarryFourierDataAt
              (N := Nseq M) w b (Rseq M) e carry
              tu.1 tu.2)
            hwLarge hRM).le
    have hmain :=
      χ.norm_selectedCFZCanonicalEulerFourierMainTerm_sub_one_le_of_interior
        (N := Nseq M) hkTwo hwExceptional hcoprime e hRM
        hinteriorErrorNonneg hinterior
    have hmassIdentity :
        (∫ tu :
            (SelectedCFZFormIndex e → ℝ) ×
              (SelectedCFZFormIndex e → ℝ),
          ‖χ.selectedCFZCanonicalArchimedeanBaseline e tu‖
          ∂(volume.prod volume)) =
        baselineMass e := by
      rfl
    rw [hmassIdentity] at hmain
    have hinteriorM := hinteriorMass e
    have hbound :
        ‖χ.selectedCFZCanonicalEulerFourierMainTerm
              (N := Nseq M) (Rseq M)
              (primorial w) b e -
            1‖ ≤ η / 2 := by
      exact hmain.trans (by linarith)
    simpa only [canonicalMainTerm, Nseq, Rseq] using hbound
  have hassembly :=
    eventually_reducedResidues_hasLinearFormsCondition_of_eventually_complex_triangle_error_le
      ν canonicalMainTerm
      (cyclicError := η / 2)
      (mainTermError := η / 2)
      hcyclic hmainTerm
  have hhalf : η / 2 + η / 2 = η := by
    ring
  simpa only [ν, χ, hhalf] using hassembly

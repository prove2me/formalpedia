-- Prove2me | Theorems.hex_fc.hex_4b.Thm_GlobalTheory_DegCnt_PairMean_genBy_of_genus
-- name    : GlobalTheory.DegCnt.PairMean.genBy_of_genus
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:33:34.055424+00:00
-- url     : https://prove2.me/theorems/fc4b9322-840d-5fe9-bd76-c3371551fbf4
-- title:
--   Pair Mean: gen By of genus
-- statement:
--   The Pair Mean construction uses the gen By of genus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiscNResNeZero.lean#L97-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiscNResNeZero.lean#L97-L135

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_e7.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeanPrimitiveSublatticesGenusDefiniteLatticeStatement
import Definitions.hex_0d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairsIsometryNoFixedVectorCountBoundStatement
import Definitions.hex_8a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountIsometryPairsWithGivenFixedSpaceStatement
import Definitions.hex_20.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianGenusMassEqOrbitStabilizerMassStatement
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_29.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootDiscrGeThreeHalvesOfIsTotallyComplex
import Definitions.hex_d0.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscNResNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.PairMean
open Formalism.HermitianLatticesTheory GlobalTheory.Mass
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem GlobalTheory.DegCnt.PairMean.genBy_of_genus (h : V →ₗ⋆[K] V →ₗ[K] K) (hs : h.IsSymm) {M N : Submodule (𝓞 K) V}
    (hM : Submodule.IsLattice K M) (hN : N ∈ genus h M) (hNd : N ≤ Formalism.HermitianLatticesTheory.dual h N) (h0 : discN h N ≠ 0)
    (t : V) (ht : t ∈ Formalism.HermitianLatticesTheory.dual h M) (htM : ∀ y ∈ Formalism.HermitianLatticesTheory.dual h M, ∃ r : 𝓞 K, y - r • t ∈ M) :
    GenBy (Formalism.HermitianLatticesTheory.dual h N) N 1 := by sorry

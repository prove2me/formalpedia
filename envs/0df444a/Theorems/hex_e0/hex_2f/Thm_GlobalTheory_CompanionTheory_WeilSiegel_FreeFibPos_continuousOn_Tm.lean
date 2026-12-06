-- Prove2me | Theorems.hex_e0.hex_2f.Thm_GlobalTheory_CompanionTheory_WeilSiegel_FreeFibPos_continuousOn_Tm
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.FreeFibPos.continuousOn_Tm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:06:15.749058+00:00
-- url     : https://prove2.me/theorems/e02fd1e2-c4a1-5ff2-9ae5-27b318b49977
-- title:
--   Free Fib Pos: continuous On Tm
-- statement:
--   The Free Fib Pos construction uses the continuous On Tm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankOneFibreMeasureLocal.lean#L143-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankOneFibreMeasureLocal.lean#L143-L151

import Mathlib
import Definitions.hex_03.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianFormPrimitiveVectorPairingStatement
import Definitions.hex_84.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientMeasureByInvariantSubgroupStatement
import Definitions.hex_ee.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationHaarBaseStatement
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_b8.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatricesLocallyCompactBorel
import Definitions.hex_db.hex_3b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WittExtensionArtinianRingStatement
import Definitions.hex_b6.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearlyIndependentFramesOpen
import Definitions.hex_fe.hex_a5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitsOpenEmbeddingLocalTensorStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_08.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneFibreMeasureLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.FreeFibPos
variable {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]

theorem GlobalTheory.CompanionTheory.WeilSiegel.FreeFibPos.continuousOn_Tm (hU : IsOpenEmbedding (Units.val : Kˣ → K)) {s : K →+* K}
    (hsc : Continuous s) {M : ℕ} (J : Matrix (Fin M) (Fin M) K) (x : Fin M → K) (h r : K) :
    ContinuousOn (Tm s J x h r) {Y | IsUnit (bet s J x Y)} := by sorry

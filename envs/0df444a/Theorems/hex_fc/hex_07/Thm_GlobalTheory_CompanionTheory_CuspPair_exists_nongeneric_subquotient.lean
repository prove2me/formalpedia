-- Prove2me | Theorems.hex_fc.hex_07.Thm_GlobalTheory_CompanionTheory_CuspPair_exists_nongeneric_subquotient
-- name    : GlobalTheory.CompanionTheory.CuspPair.exists_nongeneric_subquotient
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:01:47.050338+00:00
-- url     : https://prove2.me/theorems/fc0796fd-3a95-532e-a25d-2088f323dc12
-- title:
--   Cusp Pair: exists nongeneric subquotient
-- statement:
--   The Cusp Pair construction uses the exists nongeneric subquotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReducibleCuspidalPairNongenericSubquotient.lean#L121-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReducibleCuspidalPairNongenericSubquotient.lean#L121-L141

import Mathlib
import Definitions.hex_be.hex_1c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_CuspLinesIrr
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_52.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalIsGenericStatement
import Definitions.hex_e6.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerHeredityStatement
import Definitions.hex_f2.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinrankEqProdOfNonemptyEquiv
import Definitions.hex_7c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwKerWhitCharReflect
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_62.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionTensorProductHasFiniteLength
import Definitions.hex_5e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleSmoothQuotient
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGL
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_a7.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReducibleCuspidalPairNongenericSubquotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir Zc
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspPair
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.CuspPair.exists_nongeneric_subquotient : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    WhitRankIrr k → ∀ (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 →
    ∀ (x y : IrrGL k) (N : ℕ) (hd : ∑ a, (![x, y] a).1 = N), x.IsCusp → y.IsCusp →
      ¬ (prodIrr ![x, y] hd).IsIrreducible →
      ∃ τ : IrrRep (GL (Fin N) k), IsSubquotient τ.ρ (prodIrr ![x, y] hd) ∧ ¬ IsGenericFor ψ τ.ρ := by sorry

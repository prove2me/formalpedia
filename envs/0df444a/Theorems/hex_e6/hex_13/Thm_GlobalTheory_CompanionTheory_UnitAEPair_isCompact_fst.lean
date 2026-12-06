-- Prove2me | Theorems.hex_e6.hex_13.Thm_GlobalTheory_CompanionTheory_UnitAEPair_isCompact_fst
-- name    : GlobalTheory.CompanionTheory.UnitAEPair.isCompact_fst
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T22:26:57.154956+00:00
-- url     : https://prove2.me/theorems/e613d30c-4457-5cb1-a4b9-15445a4df5b8
-- title:
--   Unit AEPair: is Compact fst
-- statement:
--   The Unit AEPair construction uses the is Compact fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitAlmostEverywhereFacts.lean#L72-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitAlmostEverywhereFacts.lean#L72-L78

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_d5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyBezoutSeparableDerivativeAdicIntegersStatement
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMaxCompactGLOfCommuteEtaleCharpolyBoundedStatement
import Definitions.hex_45.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralConjEtaleMemCentralizerMulIntegralGLStatement
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertIntegralTwistedConjugatesTwistedCentralizerStatement
import Definitions.hex_25.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyDefiniteUnitaryLocalPointMemMaxCompact
import Definitions.hex_c6.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitAlmostEverywhereFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitAEPair
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.UnitAEPair.isCompact_fst {A B : Type} [Group A] [TopologicalSpace A] [T2Space A] [Group B] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] (t : A × B)
    (h : IsCompact (closure (Subgroup.zpowers t : Set (A × B)))) :
    IsCompact (closure (Subgroup.zpowers t.1 : Set A)) := by sorry

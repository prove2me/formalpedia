-- Prove2me | Theorems.hex_f1.hex_c2.Thm_GlobalTheory_CompanionTheory_HCRep_exists_monic_aeval_add
-- name    : GlobalTheory.CompanionTheory.HCRep.exists_monic_aeval_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:07:09.47971+00:00
-- url     : https://prove2.me/theorems/f1c2e2b9-6420-54cd-ab34-49fc9f6a90cd
-- title:
--   HCRep: exists monic aeval add
-- statement:
--   The HCRep construction uses the exists monic aeval add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchLieDerivativeExists.lean#L26-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchLieDerivativeExists.lean#L26-L62

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_16.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmMemArchSmooth
import Definitions.hex_9a.hex_34.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_CasOfCapelliVec
import Definitions.hex_76.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaOpCommLiB
import Definitions.hex_9e.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirMemCenterEnvelopingStatement
import Definitions.hex_ec.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaOperatorEqCasimirSumStatement
import Definitions.hex_fb.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaOperatorCommutesInfiniteGlStatement
import Definitions.hex_fe.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactSpanFiniteDimStableStatement
import Definitions.hex_0d.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaplacianMonicAnnihilatorMeasureStatement
import Definitions.hex_c5.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchLieDerivativeExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HCRep
open AutomorphicForm GlobalTheory.CompanionTheory.ArchSmooth

theorem GlobalTheory.CompanionTheory.HCRep.exists_monic_aeval_add {M : Type*} [AddCommGroup M] [Module ℂ M] (Ω T : Module.End ℂ M)
    (hc : Commute Ω T) (W : Submodule ℂ M) [FiniteDimensional ℂ W] (hT : ∀ w ∈ W, T w ∈ W)
    (q : Polynomial ℂ) (hq : q.Monic) (hqW : ∀ w ∈ W, Polynomial.aeval Ω q w = 0) {v : M} (hv : v ∈ W) :
    ∃ P : Polynomial ℂ, P.Monic ∧ 0 < P.natDegree ∧ Polynomial.aeval (Ω + T) P v = 0 := by sorry

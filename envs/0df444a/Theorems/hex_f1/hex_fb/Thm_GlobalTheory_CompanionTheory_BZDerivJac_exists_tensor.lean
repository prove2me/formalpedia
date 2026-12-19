-- Prove2me | Theorems.hex_f1.hex_fb.Thm_GlobalTheory_CompanionTheory_BZDerivJac_exists_tensor
-- name    : GlobalTheory.CompanionTheory.BZDerivJac.exists_tensor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:20:36.215616+00:00
-- url     : https://prove2.me/theorems/f1fbc091-2124-5c6d-bca1-f7115913be96
-- title:
--   BZDeriv Jac: exists tensor
-- statement:
--   The BZDeriv Jac construction uses the exists tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeJacquetHolds.lean#L297-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeJacquetHolds.lean#L297-L312

import Mathlib
import Definitions.hex_5d.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_DerivJac
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_49.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZeroStatement
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_c6.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernelStatement
import Definitions.hex_8b.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviIrreducibleTensorDecompositionStatement
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleSubquotientParabolicProductTwoFiniteL
import Definitions.hex_97.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLength
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_0a.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeJacquetHolds
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_78.hex_31.Thm_GlobalTheory_SmGL_MultiIrr_exists_tensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZDerivJac
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZDerivJac.exists_tensor (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) {n t : ℕ} {X W : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup W] [Module ℂ W] (T : Representation ℂ (Levi k fun a => Fin (dd n t a)) X) (hs : IsSmooth T)
    (hT : HasFiniteLength T) (A : Representation ℂ (GL (Fin n) k) W) (hAi : A.IsIrreducible)
    (h : IsSubquotient A (T.comp (iota n t) : Representation ℂ (GL (Fin n) k) X)) :
    ∃ σ : ∀ a, IrrCl (GL (Fin (dd n t a)) k), IsSubquotient (piTensor fun a => (σ a).rep.ρ) T ∧
      Nonempty (Representation.Equiv (σ 0).rep.ρ A) := by sorry

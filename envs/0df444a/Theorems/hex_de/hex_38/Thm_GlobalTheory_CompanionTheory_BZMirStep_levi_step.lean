-- Prove2me | Theorems.hex_de.hex_38.Thm_GlobalTheory_CompanionTheory_BZMirStep_levi_step
-- name    : GlobalTheory.CompanionTheory.BZMirStep.levi_step
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:39:49.735283+00:00
-- url     : https://prove2.me/theorems/de3849aa-c41b-5159-8d99-6226d73e1d52
-- title:
--   BZMir Step: levi step
-- statement:
--   The BZMir Step construction uses the levi step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquiv.lean#L151-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquiv.lean#L151-L217

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_0f.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZero
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirStep
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZMirStep.levi_step (ψ : AddChar k Circle) {m n : ℕ} (hnm : n ≤ m) (a : derUnipM k m n) :
    ∃ h : ((levi k (m + 1)).comp (Mir k m).subtype) (a : Mir k m) ∈ derUnipM k (m + 1) n,
      derCharM k ψ (m + 1) n ⟨_, h⟩ = derCharM k ψ m n a := by sorry

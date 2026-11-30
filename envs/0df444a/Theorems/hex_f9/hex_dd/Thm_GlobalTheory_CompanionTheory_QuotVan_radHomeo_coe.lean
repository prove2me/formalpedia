-- Prove2me | Theorems.hex_f9.hex_dd.Thm_GlobalTheory_CompanionTheory_QuotVan_radHomeo_coe
-- name    : GlobalTheory.CompanionTheory.QuotVan.radHomeo_coe
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:50:43.023151+00:00
-- url     : https://prove2.me/theorems/f9dde7a3-05a6-5024-9b43-a470c164dc03
-- title:
--   Quot Van: rad Homeo coe
-- statement:
--   The Quot Van construction uses the rad Homeo coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulVecMemUniRad.lean#L106-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulVecMemUniRad.lean#L106-L107

import Mathlib
import Definitions.hex_e9.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMulRightInvariantOfCenter
import Definitions.hex_06.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulVecMemUniRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotVan
variable {n : ℕ} {W₁ W₂ : Submodule ℂ (Fin n → ℂ)}

theorem GlobalTheory.CompanionTheory.QuotVan.radHomeo_coe (hW : W₁ ≤ W₂) (X : nilrad W₁ W₂) :
    (((radHomeo hW X : (uniRad hW).subgroupOf (flagStab W₁ W₂)) : flagStab W₁ W₂) : GL (Fin n) ℂ) = uOf hW X := by sorry

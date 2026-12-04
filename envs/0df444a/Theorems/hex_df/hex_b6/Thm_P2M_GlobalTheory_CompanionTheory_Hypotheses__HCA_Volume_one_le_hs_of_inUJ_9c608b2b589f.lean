-- Prove2me | Theorems.hex_df.hex_b6.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Volume_one_le_hs_of_inUJ_9c608b2b589f
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Volume_one_le_hs_of_inUJ_9c608b2b589f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:05:01.542283+00:00
-- url     : https://prove2.me/theorems/dfb615e4-f8ee-5d18-83fa-94037d15e0a9
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Volume one le hs of in UJ 9c608b2b589f: P2 M Global Theory Companion Theory Hypotheses  HCA Volume one le hs of in UJ 9c608b2b589f
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Volume one le hs of in UJ 9c608b2b589f construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Volume one le hs of in UJ 9c608b2b589f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RpowNegLeOfDichotomy.lean#L23-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RpowNegLeOfDichotomy.lean#L23-L42

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_04.hex_70.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_OneAddHsInvPowLintegralLtTop
import Definitions.hex_0e.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RpowNegLeOfDichotomy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Volume
open MeasureTheory

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Volume_one_le_hs_of_inUJ_9c608b2b589f {n : ℕ} (hn : 0 < n) (ε : Fin n → Bool) (g : Matrix (Fin n) (Fin n) ℂ)
    (h : Formalism.REAL.inUJ ε g) : 1 ≤ Formalism.REAL.hs g := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Volume».«one_le_hs_of_inUJ» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Volume_one_le_hs_of_inUJ_9c608b2b589f

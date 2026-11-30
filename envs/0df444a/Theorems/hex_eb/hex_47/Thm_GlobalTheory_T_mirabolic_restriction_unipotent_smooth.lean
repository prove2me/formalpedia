-- Prove2me | Theorems.hex_eb.hex_47.Thm_GlobalTheory_T_mirabolic_restriction_unipotent_smooth
-- name    : GlobalTheory.T.mirabolic_restriction_unipotent_smooth
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:03:11.443522+00:00
-- url     : https://prove2.me/theorems/eb4757f2-4da9-5536-946a-c3880a8cd271
-- title:
--   T: mirabolic restriction unipotent smooth
-- statement:
--   The T construction uses the mirabolic restriction unipotent smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicRestrictionUnipotentSmoothStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicRestrictionUnipotentSmoothStatement.lean#L7-L8

import Mathlib
import Definitions.hex_80.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicRestrictionUnipotentSmooth
import Mathlib
import Definitions.hex_53.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipMir
import Definitions.hex_b2.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicRestrictionUnipotentSmoothStatement
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.BZMir GroundTheory.LocalField Matrix GlobalTheory.CompanionTheory.MirFourier
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mirabolic_restriction_unipotent_smooth : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (Mir k n) V), IsSmooth τ → IsSmooth (τ.comp (unipMir k n)) := by sorry

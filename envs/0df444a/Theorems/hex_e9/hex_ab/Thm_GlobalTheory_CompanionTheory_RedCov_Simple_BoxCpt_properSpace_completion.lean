-- Prove2me | Theorems.hex_e9.hex_ab.Thm_GlobalTheory_CompanionTheory_RedCov_Simple_BoxCpt_properSpace_completion
-- name    : GlobalTheory.CompanionTheory.RedCov.Simple.BoxCpt.properSpace_completion
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:31:12.276603+00:00
-- url     : https://prove2.me/theorems/e9ab401a-3b74-5f00-a235-369fcab8517f
-- title:
--   Box Cpt: proper Space completion
-- statement:
--   The Box Cpt construction uses the proper Space completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicBoxCompact.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicBoxCompact.lean#L12-L22

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_3c.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroMemBoxF
import Definitions.hex_41.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicBoxCompact
import Theorems.hex_a8.hex_bb.Thm_GlobalTheory_AdeleCocompact_properSpace_completion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Simple
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Simple GlobalTheory.CompanionTheory.RedCov.Simple.BoxCpt

theorem GlobalTheory.CompanionTheory.RedCov.Simple.BoxCpt.properSpace_completion (F : Type) [Field F] [NumberField F] (w : InfinitePlace F) :
    ProperSpace w.Completion := by sorry

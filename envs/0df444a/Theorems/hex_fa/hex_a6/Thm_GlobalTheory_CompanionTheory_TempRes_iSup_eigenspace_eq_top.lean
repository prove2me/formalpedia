-- Prove2me | Theorems.hex_fa.hex_a6.Thm_GlobalTheory_CompanionTheory_TempRes_iSup_eigenspace_eq_top
-- name    : GlobalTheory.CompanionTheory.TempRes.iSup_eigenspace_eq_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:35:21.34019+00:00
-- url     : https://prove2.me/theorems/faa6d0bb-0aaf-576b-86c3-a16a4e78713c
-- title:
--   Temp Res: i Sup eigenspace eq top
-- statement:
--   The Temp Res construction uses the i Sup eigenspace eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TemperedRestriction.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TemperedRestriction.lean#L15-L18

import Mathlib
import Definitions.hex_d9.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransfer
import Definitions.hex_39.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedRestriction
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne Module
open PositivityTheory.Pf1.CLGD.DescRes LocalGlobalAboveLAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TempRes
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem GlobalTheory.CompanionTheory.TempRes.iSup_eigenspace_eq_top {f : End ℂ V} (hf : f.IsSemisimple) : ⨆ α, f.eigenspace α = ⊤ := by sorry

-- Prove2me | Theorems.hex_fa.hex_4a.Thm_GlobalTheory_CompanionTheory_AdmDict_isAdmissible_iff
-- name    : GlobalTheory.CompanionTheory.AdmDict.isAdmissible_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:18:02.921371+00:00
-- url     : https://prove2.me/theorems/fa4a2953-b472-54fe-8999-13dfb6da32fc
-- title:
--   Adm Dict: is Admissible iff
-- statement:
--   The Adm Dict construction uses the is Admissible iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FixedEqFixedVectors.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FixedEqFixedVectors.lean#L16-L27

import Definitions.hex_91.hex_f9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_CuspGenericWhittaker_CuspGeneric
import Definitions.hex_df.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FixedEqFixedVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Whit
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdmDict

theorem GlobalTheory.CompanionTheory.AdmDict.isAdmissible_iff : ∀ {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V), GlobalTheory.PRep.IsAdmissible ρ ↔ GroundTheory.Automorphic.IsAdmissible ρ := by sorry

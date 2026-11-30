-- Prove2me | Theorems.hex_e9.hex_82.Thm_GlobalTheory_CompanionTheory_IwasawaDict_unipB_eq_unipotent
-- name    : GlobalTheory.CompanionTheory.IwasawaDict.unipB_eq_unipotent
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:19:28.498798+00:00
-- url     : https://prove2.me/theorems/e9826e68-11f5-54bd-a724-b02807896c5f
-- title:
--   Iwasawa Dict: unip B eq unipotent
-- statement:
--   The Iwasawa Dict construction uses the unip B eq unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipBEqUnipotent.lean#L6-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipBEqUnipotent.lean#L6-L12

import Definitions.hex_91.hex_f9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_CuspGenericWhittaker_CuspGeneric
import Definitions.hex_4e.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipBEqUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Whit
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwasawaDict

theorem GlobalTheory.CompanionTheory.IwasawaDict.unipB_eq_unipotent : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : ℕ),
    unipB k (Fin n) = GroundTheory.Automorphic.Iwasawa.unipotent k n := by sorry

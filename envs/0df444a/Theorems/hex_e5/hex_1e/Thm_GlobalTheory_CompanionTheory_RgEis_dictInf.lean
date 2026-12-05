-- Prove2me | Theorems.hex_e5.hex_1e.Thm_GlobalTheory_CompanionTheory_RgEis_dictInf
-- name    : GlobalTheory.CompanionTheory.RgEis.dictInf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:42:40.074718+00:00
-- url     : https://prove2.me/theorems/e51e4c3c-1f81-5682-8598-244b25ab6a2a
-- title:
--   Rg Eis: dict Inf
-- statement:
--   The Rg Eis construction uses the dict Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanLocalGlobalDictionary.lean#L94-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanLocalGlobalDictionary.lean#L94-L101

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_7b.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanLocalGlobalDictionary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEis
open scoped TensorProduct NumberField.AdeleRing NumberField.LiesOver
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels PositivityTheory.RgEis GroundTheory.Automorphic.Reduction
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.RgEis.dictInf : DictInf := by sorry

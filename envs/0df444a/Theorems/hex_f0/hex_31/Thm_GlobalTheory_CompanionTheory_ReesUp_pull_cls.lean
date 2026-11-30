-- Prove2me | Theorems.hex_f0.hex_31.Thm_GlobalTheory_CompanionTheory_ReesUp_pull_cls
-- name    : GlobalTheory.CompanionTheory.ReesUp.pull_cls
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:11:28.865751+00:00
-- url     : https://prove2.me/theorems/f0319d34-ae2c-5132-9f89-a39c2cbbd834
-- title:
--   Rees Up: pull cls
-- statement:
--   The Rees Up construction uses the pull cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompShiftZero.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompShiftZero.lean#L71-L73

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_e0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompShiftZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReesUp
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} (Φ : Flt F)

theorem GlobalTheory.CompanionTheory.ReesUp.pull_cls (F : C ⥤ ModuleCat.{w} R) (G : C' ⥤ C) (j : ℕ) (a : Cn F j) (ha : (cx F).d j a = 0)
    (hb : (cx (G ⋙ F)).d j ((Mor.restrict F G).pullC j a) = 0) :
    (Mor.restrict F G).pull j ((cx F).cls a ha) = (cx (G ⋙ F)).cls ((Mor.restrict F G).pullC j a) hb := by sorry

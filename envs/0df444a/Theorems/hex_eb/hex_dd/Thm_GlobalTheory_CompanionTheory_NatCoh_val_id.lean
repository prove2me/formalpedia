-- Prove2me | Theorems.hex_eb.hex_dd.Thm_GlobalTheory_CompanionTheory_NatCoh_val_id
-- name    : GlobalTheory.CompanionTheory.NatCoh.val_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:13:20.458521+00:00
-- url     : https://prove2.me/theorems/ebdd6e0e-fb28-5733-8159-a21e293649b2
-- title:
--   Nat Coh: val id
-- statement:
--   The Nat Coh construction uses the val id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L21-L21

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' v u v' u' v'' u''
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NatCoh

theorem GlobalTheory.CompanionTheory.NatCoh.val_id (x : Mn) : val (𝟙 x) = 0 := by sorry

-- Prove2me | Theorems.hex_dd.hex_c0.Thm_GlobalTheory_CompanionTheory_CatCohProd_pull_d
-- name    : GlobalTheory.CompanionTheory.CatCohProd.pull_d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:10:03.26732+00:00
-- url     : https://prove2.me/theorems/ddc0dc89-133a-5f7b-8e63-e174dc9a29e5
-- title:
--   Cat Coh Prod: pull d
-- statement:
--   The Cat Coh Prod construction uses the pull d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PiHBijective.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PiHBijective.lean#L24-L26

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_92.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiHBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CatCohProd
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {ι : Type w}

theorem GlobalTheory.CompanionTheory.CatCohProd.pull_d (F : ι → (C ⥤ ModuleCat.{w} R)) (n : ℕ) (a : Cn (piF F) n) (i : ι) :
    (piProj F i).pullC (n + 1) (d (piF F) n a) = d (F i) n ((piProj F i).pullC n a) := by sorry

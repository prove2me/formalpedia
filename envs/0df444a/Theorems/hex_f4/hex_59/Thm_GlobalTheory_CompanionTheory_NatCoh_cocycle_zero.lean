-- Prove2me | Theorems.hex_f4.hex_59.Thm_GlobalTheory_CompanionTheory_NatCoh_cocycle_zero
-- name    : GlobalTheory.CompanionTheory.NatCoh.cocycle_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:08:04.901357+00:00
-- url     : https://prove2.me/theorems/f4595c66-6242-5226-9efc-24458f5cfdd6
-- title:
--   Nat Coh: cocycle zero
-- statement:
--   The Nat Coh construction uses the cocycle zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L288-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L288-L301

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
variable {R : Type} [CommRing R] (N : Mn ⥤ ModuleCat.{w} R)

theorem GlobalTheory.CompanionTheory.NatCoh.cocycle_zero {p : ℕ} (e : Ch (p + 2) → Vv N) (he : d N (p + 2) (e : Cn N (p + 2)) = 0)
    (h0 : ∀ k, e (E 0 k) = 0) (h1 : ∀ k, e (E 1 k) = 0) (s : Ch (p + 2)) : e s = 0 := by sorry

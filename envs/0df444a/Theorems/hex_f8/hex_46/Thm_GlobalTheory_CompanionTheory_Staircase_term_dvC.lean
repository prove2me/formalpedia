-- Prove2me | Theorems.hex_f8.hex_46.Thm_GlobalTheory_CompanionTheory_Staircase_term_dvC
-- name    : GlobalTheory.CompanionTheory.Staircase.term_dvC
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:27:21.655485+00:00
-- url     : https://prove2.me/theorems/f8460176-0480-55bd-8892-d931253566d1
-- title:
--   Staircase: term dv C
-- statement:
--   The Staircase construction uses the term dv C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignCancel.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignCancel.lean#L20-L23

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_0b.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Staircase
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]

theorem GlobalTheory.CompanionTheory.Staircase.term_dvC {F : C ⥤ ModuleCat.{0} R} (T : Res.{1} F) (hT : T.Good) (t : ℕ) {p n : ℕ}
    (s : ComposableArrows C n) (a : Cn (T.K t) p) (g : Fin (p + 1) → Fin (n + 1)) (hg : Monotone g) :
    term (T.K (t + 1)) s (T.dvC t p a) g hg = T.dv t _ (term (T.K t) s a g hg) := by sorry

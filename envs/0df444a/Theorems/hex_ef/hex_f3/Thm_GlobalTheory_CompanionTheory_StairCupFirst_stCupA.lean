-- Prove2me | Theorems.hex_ef.hex_f3.Thm_GlobalTheory_CompanionTheory_StairCupFirst_stCupA
-- name    : GlobalTheory.CompanionTheory.StairCupFirst.stCupA
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:27:16.557165+00:00
-- url     : https://prove2.me/theorems/eff34816-7085-585b-af98-71a0ea64aa40
-- title:
--   Stair Cup First: st Cup A
-- statement:
--   The Stair Cup First construction uses the st Cup A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StairCupFirst.lean#L31-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StairCupFirst.lean#L31-L49

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_a5.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StairCupFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StairCupFirst
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {F₁ F₂ F₃ : C ⥤ ModuleCat.{0} R}
  {T₁ : Res.{1} F₁} {T₂ : Res.{1} F₂} {T₃ : Res.{1} F₃} {P : Pairing F₁ F₂ F₃}

theorem GlobalTheory.CompanionTheory.StairCupFirst.stCupA : CrystallineSemistableComparison.E.CupLeib.{1} → CrystallineSemistableComparison.E.StCupA := by sorry

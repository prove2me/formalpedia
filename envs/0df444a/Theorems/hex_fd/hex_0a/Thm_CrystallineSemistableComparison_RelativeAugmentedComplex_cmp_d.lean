-- Prove2me | Theorems.hex_fd.hex_0a.Thm_CrystallineSemistableComparison_RelativeAugmentedComplex_cmp_d
-- name    : CrystallineSemistableComparison.RelativeAugmentedComplex.cmp_d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:57:22.377785+00:00
-- url     : https://prove2.me/theorems/fd0ab711-793e-5524-b1b8-24b774a9de1d
-- title:
--   Relative Augmented Complex: cmp d
-- statement:
--   The Relative Augmented Complex construction uses the cmp d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/TerminalRes.lean#L124-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/TerminalRes.lean#L124-L137

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_08.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TerminalRes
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
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.RelativeAugmentedComplex
variable {R : Type} [CommRing R]
variable {C : Type u} [Category.{v} C] {I : Type t} [Category.{t'} I] (π : C ⥤ I) (F : C ⥤ ModuleCat.{w} R)

theorem CrystallineSemistableComparison.RelativeAugmentedComplex.cmp_d {p q : ℕ} (f : Cn (relCn π F q) p) (c : ComposableArrows C q) :
    cmp π F (d _ p f) c = d _ p (cmp π F f c) := by sorry

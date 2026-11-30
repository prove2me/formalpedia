-- Prove2me | Theorems.hex_e2.hex_c0.Thm_CrystallineSemistableComparison_AdicCoh_isSys
-- name    : CrystallineSemistableComparison.AdicCoh.isSys
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:22:20.47902+00:00
-- url     : https://prove2.me/theorems/e2c09ee5-c1f2-57fb-8e0e-f2bde2019977
-- title:
--   Adic Coh: is Sys
-- statement:
--   The Adic Coh construction uses the is Sys property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/CupCastRight.lean#L76-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/CupCastRight.lean#L76-L87

import Mathlib
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
import Definitions.hex_b8.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_CupCastRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicCoh
variable (l : ℕ) [Fact l.Prime]

theorem CrystallineSemistableComparison.AdicCoh.isSys (hI : ZIn) (X : Scheme.{0}) (hX : IsUnit (l : Γ(X, ⊤))) (n i : ℤ)
    (hfin : ∀ k, Finite (Ht (l ^ k) (sch.obj X) n i)) :
    Adic.IsSys l (fun k => HtL l k (sch.obj X) n i) (fun m m' => red (l ^ m) (l ^ m') (sch.obj X) n i) := by sorry

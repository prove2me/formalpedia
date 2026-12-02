-- Prove2me | Theorems.hex_e8.hex_5d.Thm_CrystallineSemistableComparison_GlueLim_cup_uniq
-- name    : CrystallineSemistableComparison.GlueLim.cup_uniq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:42:23.910865+00:00
-- url     : https://prove2.me/theorems/e85db863-967c-5d5b-9175-0792814e961c
-- title:
--   Glue Lim: cup uniq
-- statement:
--   The Glue Lim construction uses the cup uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/ActSmul.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/ActSmul.lean#L28-L31

import Mathlib
import Definitions.hex_02.hex_71.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimAlg
import Definitions.hex_bd.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_ActSmul
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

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
open CrystallineSemistableComparison
open CrystallineSemistableComparison.GlueLim
variable {R : Type} [CommRing R] {Γ : Type} (S : ℕ → Sys.{1} R) {σ : Γ → R →+* R} (act : ∀ j g, Sys.Hom (S j) (S j) (σ g))
variable (one : ∀ n, (S 0).M n) (cup : ∀ n i j, (S i).M n → (S j).M n → (S (i + j)).M n)

theorem CrystallineSemistableComparison.GlueLim.cup_uniq {i j : ℕ} (x : (limAlg S act one cup).N i) (y : (limAlg S act one cup).N j)
    (z z' : (limAlg S act one cup).N (i + j)) (hz : (limAlg S act one cup).cup x y z) (hz' : (limAlg S act one cup).cup x y z') :
    z = z' := by sorry

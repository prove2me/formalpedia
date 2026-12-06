-- Prove2me | Theorems.hex_fa.hex_a9.Thm_CrystallineSemistableComparison_HT_Mul_rho_cup
-- name    : CrystallineSemistableComparison.HT.Mul.rho_cup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T22:59:00.226488+00:00
-- url     : https://prove2.me/theorems/faa96c39-f898-5665-9652-19d0de14956b
-- title:
--   Mul: rho cup
-- statement:
--   The Mul construction uses the rho cup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/PowZeroSmul.lean#L72-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/PowZeroSmul.lean#L72-L76

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_c4.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedSubVal
import Definitions.hex_c4.hex_3c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_PowZeroSmul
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb Mul
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {Y : CB l K} {m : ℕ} (L : Lv Y m) (M : Model l K)
open CrystallineSemistableComparison.HT.Mul

theorem CrystallineSemistableComparison.HT.Mul.rho_cup {r r' s i j : ℕ} (h : r + r' = s) (x : Y.Fam M r i) (y : Y.Fam M r' j) (w : HG (L.QB M) r i) (w' : HG (L.QB M) r' j)
    (hr : L.Rho x w) (hr' : L.Rho y w') : L.Rho (CB.cupS h x y) (cupG (L.QB M) h w w') := by sorry

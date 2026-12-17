-- Prove2me | Theorems.hex_df.hex_45.Thm_GlobalTheory_UPoinc_UModel_sc_pos
-- name    : GlobalTheory.UPoinc.UModel.sc_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:45:29.972428+00:00
-- url     : https://prove2.me/theorems/df4521af-0374-54cc-bcdb-c91a7cd53846
-- title:
--   UModel: sc pos
-- statement:
--   The UModel construction uses the sc pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/UApproxAtZero.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/UApproxAtZero.lean#L23-L34

import Mathlib
import Definitions.hex_fe.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRatPointOfFiniteType
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UApproxAtZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.UModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {C : UCompact Xo c} {X₁ : USetup C} {p : ℕ} [Fact p.Prime] {z₁ : X₁.M.Z}

theorem GlobalTheory.UPoinc.UModel.sc_pos (t : UCTrait X₁ p z₁) : 0 < t.sc := by sorry

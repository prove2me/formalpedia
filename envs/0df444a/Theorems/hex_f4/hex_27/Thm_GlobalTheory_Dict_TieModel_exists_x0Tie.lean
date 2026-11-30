-- Prove2me | Theorems.hex_f4.hex_27.Thm_GlobalTheory_Dict_TieModel_exists_x0Tie
-- name    : GlobalTheory.Dict.TieModel.exists_x0Tie
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:27:59.6894+00:00
-- url     : https://prove2.me/theorems/f4274eed-c028-5b46-8649-61c5c066ded3
-- title:
--   Tie Model: exists x0 Tie
-- statement:
--   The Tie Model construction uses the exists x0 Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SpanningFamilies/CoeffCongFactor.lean#L384-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SpanningFamilies/CoeffCongFactor.lean#L384-L419

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_2b.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_CoeffCongFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open GlobalTheory.SW.Lev
open Formalism.L2.Pj
open scoped Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.TieModel
noncomputable section
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E] {r n : ℕ} {X : Data E r}
variable {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.Dict.TieModel.exists_x0Tie (d : DeltaDat Xo c n) (hpd : Nat.Coprime d.pd l.M) {X : Data E (Dw.p + Dw.q)}
    (D : SW.Level X) (hm : D.𝔪 ≤ Mfr l) (hn : Dw.p + Dw.q ≤ n) {L : Lt E (Dw.p + Dw.q)} (hL : L ∈ D.lats)
    {δ : Dw.La →ₗ[𝓞 E] (Fin (Dw.p + Dw.q) → E)} (hδ : ∀ a, δ a ∈ L) (hon : L ≤ LinearMap.range δ ⊔ Mfr l • L)
    (rk : Bool) : ∃ x0, IsBaseClassLevelAdapted d D hn x0 δ ∧ AdmX (l := l) rk x0 := by sorry

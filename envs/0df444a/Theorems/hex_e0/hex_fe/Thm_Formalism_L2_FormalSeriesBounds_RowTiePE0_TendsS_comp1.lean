-- Prove2me | Theorems.hex_e0.hex_fe.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_comp1
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePE0.TendsS.comp1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T09:39:38.756092+00:00
-- url     : https://prove2.me/theorems/e0fe9747-6740-4065-a2e9-59f7ce327bbc
-- title:
--   Tends S: comp1
-- statement:
--   The Tends S construction uses the comp1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/EndomorphismLimitIntegral.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/EndomorphismLimitIntegral.lean#L42-L47

import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
import Definitions.hex_51.hex_36.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieProj
import Definitions.hex_b8.hex_2e.Def_Formalism_LocalToGlobal_CharacterGerms_EndomorphismLimitIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePE0
open PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.RowTiePE0.TendsS.comp1 {n : ℕ} {φ : ℕ → Pt C 1 dd} {Φ : Pt C 1 dd} {b : ℕ → Pt C n dd} {B : Pt C n dd}
    (hb0 : ∀ k i, constantCoeff (b k i) = 0) (hB0 : ∀ i, constantCoeff (B i) = 0)
    (hφ : ∀ i, TendsS V (fun k => φ k i) (Φ i)) (hb : ∀ i, TendsS V (fun k => b k i) (B i)) (i : Fin dd) :
    TendsS V (fun k => comp1 (φ k) (b k) i) (comp1 Φ B i) := by sorry

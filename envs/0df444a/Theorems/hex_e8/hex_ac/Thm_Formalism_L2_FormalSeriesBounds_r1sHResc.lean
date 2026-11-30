-- Prove2me | Theorems.hex_e8.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_r1sHResc
-- name    : Formalism.L2.FormalSeriesBounds.r1sHResc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T11:44:42.603992+00:00
-- url     : https://prove2.me/theorems/e8ac2383-4341-519a-8afd-b8e8546ae0bc
-- title:
--   Formal Series Bounds: r1s HResc
-- statement:
--   The Formal Series Bounds construction uses the r1s HResc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RescaleInV.lean#L89-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RescaleInV.lean#L89-L101

import Definitions.hex_ce.hex_db.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieDefs
import Definitions.hex_15.hex_95.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartFB
import Definitions.hex_8d.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_RescaleInV
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open SelfConjPoints

theorem Formalism.L2.FormalSeriesBounds.r1sHResc (C : Type) [Field C] (d : ℕ) (I : Fin 2 → Type) [∀ g, Fintype (I g)] (κ : Type) [Fintype κ]
    (X : RawChart C d I κ) (x z : κ → PowerSeries C) (hx : ∀ i, PowerSeries.constantCoeff (x i) = 0)
    (hz : ∀ i, PowerSeries.constantCoeff (z i) = 0) (c : C) :
    HH X (rc c x) z = rs 0 c (HH X x z) ∧ HH X x (rc c z) = rs 1 c (HH X x z) := by sorry

-- Prove2me | Theorems.hex_e4.hex_9b.Thm_LateralTheory_E_KillCokPf_Glue_et_pi
-- name    : LateralTheory.E.KillCokPf.Glue.et_pi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T16:04:06.114845+00:00
-- url     : https://prove2.me/theorems/e49be831-bc48-5f5a-82a7-9ff23ce6f76b
-- title:
--   Glue: et pi
-- statement:
--   The Glue construction uses the et pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CokernelKilling/KillCokOf.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CokernelKilling/KillCokOf.lean#L8-L13

import Definitions.hex_28.hex_06.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_AssembleOf
import Definitions.hex_2c.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_KillCokOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.KillCokPf.Asm
open LateralTheory LateralTheory.E LateralTheory.E.KillCokPf LateralTheory.E.KillCokPf.Glue

theorem LateralTheory.E.KillCokPf.Glue.et_pi {D : CommRingCat.{0}} {ι : Type} [Finite ι] (D₁ : ι → CommRingCat.{0}) (e : ∀ k, D ⟶ D₁ k)
    (he : ∀ k, Et (e k)) : Et (piMap D₁ e) := by sorry

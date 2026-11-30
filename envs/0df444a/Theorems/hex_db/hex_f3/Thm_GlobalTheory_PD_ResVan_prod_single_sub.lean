-- Prove2me | Theorems.hex_db.hex_f3.Thm_GlobalTheory_PD_ResVan_prod_single_sub
-- name    : GlobalTheory.PD.ResVan.prod_single_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:50:27.969977+00:00
-- url     : https://prove2.me/theorems/dbf3d7b9-cdbb-5f52-8e1f-13c8859b14d1
-- title:
--   Res Van: prod single sub
-- statement:
--   The Res Van construction uses the prod single sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResidueFunctionalVanishesOnOmegaForms.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResidueFunctionalVanishesOnOmegaForms.lean#L32-L38

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_23.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdZpowAdd
import Definitions.hex_51.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFunctionalVanishesOnOmegaForms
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
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.ResVan
variable {F : Type} [Field F] {d : ℕ}

theorem GlobalTheory.PD.ResVan.prod_single_sub (x : Fin (d + 1) → F) (hx : ∀ i, x i ≠ 0) (i j : Fin (d + 1)) :
    ∏ l, x l ^ ((Pi.single j 1 : Fin (d + 1) → ℤ) l - (Pi.single i 1 : Fin (d + 1) → ℤ) l) = x j / x i := by sorry

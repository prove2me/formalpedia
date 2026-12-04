-- Prove2me | Theorems.hex_e5.hex_02.Thm_UpperTheory_V_Loc_iota_spec
-- name    : UpperTheory.V.Loc.iota_spec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:48:26.38865+00:00
-- url     : https://prove2.me/theorems/e502e8ad-40de-552c-84fb-c97b420e1865
-- title:
--   Loc: iota spec
-- statement:
--   The Loc construction uses the iota spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/IotaSpec.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/IotaSpec.lean#L24-L27

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_47.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IotaSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Loc
open Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {Ω : Type} [Field Ω] [CharZero Ω] {v : ℕ} [Fact v.Prime]
variable [IsAlgClosure ℚ Ω]

theorem UpperTheory.V.Loc.iota_spec (j : Ω →+* Om v) (σ : GQ v) (y : Ω) : j (iota j σ y) = σ (j y) := by sorry

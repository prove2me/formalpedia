-- Prove2me | Theorems.hex_fa.hex_b1.Thm_GroundTheory_LocalField_Padic_natCast_residueField_ne_zero
-- name    : GroundTheory.LocalField.Padic.natCast_residueField_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:13:07.799478+00:00
-- url     : https://prove2.me/theorems/fab1551a-f946-5911-b03b-653a7dc4f7ac
-- title:
--   Padic: nat Cast residue Field ne zero
-- statement:
--   The Padic construction uses the nat Cast residue Field ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ExplicitQp.lean#L259-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ExplicitQp.lean#L259-L275

import Mathlib
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField ValuativeRel
open GroundTheory GroundTheory.LocalField
open Abstract GroundTheory.LocalField.FormalGroup
open GroundTheory.LocalField.Padic
variable (p : ℕ) [hp : Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω] [IsSepClosure ℚ_[p] Ω]

theorem GroundTheory.LocalField.Padic.natCast_residueField_ne_zero {m : ℕ} (hm : m.Coprime p) : (m : 𝓀[ℚ_[p]]) ≠ 0 := by sorry

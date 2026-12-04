-- Prove2me | Theorems.hex_f3.hex_aa.Thm_GlobalTheory_MixedHW_pderiv_neg_zero
-- name    : GlobalTheory.MixedHW.pderiv_neg_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:17:43.877208+00:00
-- url     : https://prove2.me/theorems/f3aa8e78-3951-5701-8826-b15f62f71712
-- title:
--   Mixed HW: pderiv neg zero
-- statement:
--   The Mixed HW construction uses the pderiv neg zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliHighestWeightVanishing.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliHighestWeightVanishing.lean#L57-L59

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_d7.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliHighestWeightVanishing
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CompactHarm
open GlobalTheory GlobalTheory.MixedHW
variable {P Q R S : ℕ}

theorem GlobalTheory.MixedHW.pderiv_neg_zero (f : Pol P Q R S) (hf : ∀ l ∈ f.vars, linePos l = true) (l : Ln P Q R S)
    (hl : linePos l = false) : pderiv l f = 0 := by sorry

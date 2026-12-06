-- Prove2me | Theorems.hex_df.hex_57.Thm_GlobalTheory_LKRes_ResSplit_comp_inclQ
-- name    : GlobalTheory.LKRes.ResSplit.comp_inclQ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:15:55.780973+00:00
-- url     : https://prove2.me/theorems/df57d865-80cc-5f0d-9df0-6cf340bfc5fc
-- title:
--   Res Split: comp incl Q
-- statement:
--   The Res Split construction uses the comp incl Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPowRootOfUnity.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPowRootOfUnity.lean#L91-L95

import Mathlib
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_5b.hex_cd.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CycFieldA
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))

theorem GlobalTheory.LKRes.ResSplit.comp_inclQ {f : ℕ} (hq : qK p K = p ^ f) (r i : ℕ) (b : Qr p r) :
    ((comp p K hq r i (inclQ p K r b) : Kn p K (r / Nat.gcd f r)) : PadicAlgCl p) =
      (frobK p (Q0 p) ^ i) (b : PadicAlgCl p) := by sorry

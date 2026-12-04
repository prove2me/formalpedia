-- Prove2me | Theorems.hex_e4.hex_f5.Thm_GlobalTheory_KapSplitNorm_norm_iota_unit
-- name    : GlobalTheory.KapSplitNorm.norm_iota_unit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:20:58.137853+00:00
-- url     : https://prove2.me/theorems/e4f5a6ff-269b-5112-a3a3-963088a8bc89
-- title:
--   Kap Split Norm: norm iota unit
-- statement:
--   The Kap Split Norm construction uses the norm iota unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ComplexPadicNormKappaSplitPrime.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ComplexPadicNormKappaSplitPrime.lean#L24-L31

import Mathlib
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_34.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ComplexPadicNormKappaSplitPrime
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.L2.Ker
open GlobalTheory GlobalTheory.KapSplitNorm

theorem GlobalTheory.KapSplitNorm.norm_iota_unit (q : ℕ) [Fact q.Prime] (ι : ℂ ≃+* ℂ_[q]) (n : ℕ) (hn : ¬ q ∣ n) {x w : ℂ} (hx : IsIntegral ℤ x)
    (hw : IsIntegral ℤ w) (hm : (n : ℂ) = x * w) : ‖ι x‖ = 1 := by sorry

-- Prove2me | Theorems.hex_dd.hex_47.Thm_GlobalTheory_Mem_LevCong_val_natCast_lt_one
-- name    : GlobalTheory.Mem.LevCong.val_natCast_lt_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:49:12.19662+00:00
-- url     : https://prove2.me/theorems/dd470f04-353a-5ff5-8487-0dbf6bfcf9c1
-- title:
--   Lev Cong: val nat Cast lt one
-- statement:
--   The Lev Cong construction uses the val nat Cast lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValNatCastLtOne.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValNatCastLtOne.lean#L12-L18

import Mathlib
import Definitions.hex_47.hex_9d.Def_Formalism_LocalToGlobal_HermitianForms_DefsGH
import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
import Definitions.hex_7a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValNatCastLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.UG Formalism.L2.Forms Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LevCong
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.Mem.LevCong.val_natCast_lt_one (v : HeightOneSpectrum (𝓞 F)) (p : ℕ) (hv : (p : 𝓞 F) ∈ v.asIdeal) :
    Valued.v (p : v.adicCompletion F) < 1 := by sorry

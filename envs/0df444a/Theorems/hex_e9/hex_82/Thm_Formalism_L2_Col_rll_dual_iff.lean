-- Prove2me | Theorems.hex_e9.hex_82.Thm_Formalism_L2_Col_rll_dual_iff
-- name    : Formalism.L2.Col.rll_dual_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:05:54.964462+00:00
-- url     : https://prove2.me/theorems/e98285b7-ebc5-5d6e-9cbc-7bdd482c8a84
-- title:
--   Col: rll dual iff
-- statement:
--   The Col construction uses the rll dual iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelLocT.lean#L310-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelLocT.lean#L310-L356

import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {E : Type} [Field E] [NumberField E] [StarRing E] (n : ℕ) [NeZero n] (ST : Finset (Pl E))
variable {ST} {π : 𝓞 E}

theorem Formalism.L2.Col.rll_dual_iff (h : BasePi ST π) (y : Fin n → E) :
    (∀ x ∈ baseLb E n ST, hStd E n x y ∈ intOE E) ↔ y ∈ rll_dLat n (star (algebraMap (𝓞 E) E π)) := by sorry

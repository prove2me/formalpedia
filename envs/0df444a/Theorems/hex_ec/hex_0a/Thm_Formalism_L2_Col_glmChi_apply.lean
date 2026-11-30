-- Prove2me | Theorems.hex_ec.hex_0a.Thm_Formalism_L2_Col_glmChi_apply
-- name    : Formalism.L2.Col.glmChi_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:22:19.392047+00:00
-- url     : https://prove2.me/theorems/ec0ae7f6-76f2-4068-a85a-a4921be85823
-- title:
--   Col: glm Chi apply
-- statement:
--   The Col construction uses the glm Chi apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlMat.lean#L146-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlMat.lean#L146-L156

import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_9c.hex_a7.Def_Formalism_LocalToGlobal_HermitianForms_PsiZeroNontrivialCharacter
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Forms (blkOf entN InJ blkMat)
variable {κ k' K : Type} [CommRing κ] [Field k'] [Field K] {n : ℕ}

theorem Formalism.L2.Col.glmChi_apply (e : κ ≃+* k') (σ₀ : K →+* ℂ) (χ : κˣ →* Kˣ) (x : κˣ) :
    glmChi e σ₀ χ (e (x : κ)) = σ₀ ((χ x : Kˣ) : K) := by sorry

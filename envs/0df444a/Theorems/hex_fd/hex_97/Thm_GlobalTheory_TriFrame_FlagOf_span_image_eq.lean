-- Prove2me | Theorems.hex_fd.hex_97.Thm_GlobalTheory_TriFrame_FlagOf_span_image_eq
-- name    : GlobalTheory.TriFrame.FlagOf.span_image_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:19:11.974042+00:00
-- url     : https://prove2.me/theorems/fd9759d7-a732-5e62-b98a-595f9f3358cf
-- title:
--   Flag Of: span image eq
-- statement:
--   The Flag Of construction uses the span image eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlagOfTriangularFrames.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlagOfTriangularFrames.lean#L16-L30

import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_c2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientBundleFrameExists
import Definitions.hex_ec.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagOfTriangularFrames
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.Vert GlobalTheory.TriFrame GlobalTheory.FlagCell
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM germ_resM)
open GlobalTheory GlobalTheory.TriFrame GlobalTheory.TriFrame.FlagOf

theorem GlobalTheory.TriFrame.FlagOf.span_image_eq {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {r : ℕ}
    (b c : Module.Basis (Fin r) K M) (h : ∀ i l, i < l → b.repr (c i) l = 0) (n : ℕ) :
    Submodule.span K (c '' {j | (j : ℕ) < n}) = Submodule.span K (b '' {j | (j : ℕ) < n}) := by sorry

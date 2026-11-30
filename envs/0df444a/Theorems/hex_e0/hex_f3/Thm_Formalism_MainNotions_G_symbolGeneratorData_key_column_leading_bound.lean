-- Prove2me | Theorems.hex_e0.hex_f3.Thm_Formalism_MainNotions_G_symbolGeneratorData_key_column_leading_bound
-- name    : Formalism.MainNotions.G.symbolGeneratorData.key_column_leading_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:56:19.419131+00:00
-- url     : https://prove2.me/theorems/e0f30e0b-8469-585c-bcb5-2a49d1b4ba96
-- title:
--   symbol Generator Data: key column leading bound
-- statement:
--   The symbol Generator Data construction uses the key column leading bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L283-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L283-L337

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (Cx : Ctx p n' r K O) (j : ℤ)

theorem Formalism.MainNotions.G.symbolGeneratorData.key_column_leading_bound (D : Formalism.BasicNotions.D7) (hB2 : admB2 D) (hC1 : CoefficientValuationLemma D) (B : Fin (Mj Cx.Fr j) → ℕ)
    (Pth : PPath (r + K) (Mj Cx.Fr j) (LLs Cx.Fr j).toLetters B) (c : ℤ) (J : Finset (Fin (r + K))) :
    bc_KP Cx.S.w Cx.Fr Cx.Q Cx.g (keyLeadingPart Cx j Pth.mu c J) (oc (omL Cx.Fr j p) Pth.mu c) := by sorry

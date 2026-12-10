-- Prove2me | Theorems.hex_f0.hex_2c.Thm_P2M_Formalism_MainNotions_Proposition5Numerics_posU_mem__27085e17b3fc
-- name    : P2M_Formalism_MainNotions_Proposition5Numerics_posU_mem__27085e17b3fc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T10:44:46.869764+00:00
-- url     : https://prove2.me/theorems/f02cff3c-464a-5f45-9ba6-b67bccd4cf1c
-- title:
--   P2 M Formalism Main Notions Proposition5 Numerics pos U mem  27085e17b3fc: P2 M Formalism Main Notions Proposition5 Numerics pos U mem  27085e17b3fc
-- statement:
--   The P2 M Formalism Main Notions Proposition5 Numerics pos U mem  27085e17b3fc construction uses the P2 M Formalism Main Notions Proposition5 Numerics pos U mem  27085e17b3fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LeCubeMul.lean#L43-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LeCubeMul.lean#L43-L59

import Definitions.hex_e8.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TriangularCountLeSq
import Definitions.hex_20.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeCubeMul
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}

theorem P2M_Formalism_MainNotions_Proposition5Numerics_posU_mem__27085e17b3fc (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (j : ℤ) (u : ℕ) (hu : u < (Fr.LLset j).card + r) :
    posU Fr (Fr.LLset j).card j u ∈ Fr.letters j ∧ ¬ Fr.IsW j (posU Fr (Fr.LLset j).card j u) := by sorry

alias «Formalism».«MainNotions».«Proposition5Numerics».«posU_mem'» := P2M_Formalism_MainNotions_Proposition5Numerics_posU_mem__27085e17b3fc

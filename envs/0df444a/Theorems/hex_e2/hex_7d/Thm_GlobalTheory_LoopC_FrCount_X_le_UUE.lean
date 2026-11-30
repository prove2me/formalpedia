-- Prove2me | Theorems.hex_e2.hex_7d.Thm_GlobalTheory_LoopC_FrCount_X_le_UUE
-- name    : GlobalTheory.LoopC.FrCount.X_le_UUE
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:35:55.087641+00:00
-- url     : https://prove2.me/theorems/e27d410a-3c33-5f6a-a638-8504e408ac29
-- title:
--   Fr Count: X le UUE
-- statement:
--   The Fr Count construction uses the X le UUE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameTermCountSublatticeBound.lean#L134-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameTermCountSublatticeBound.lean#L134-L150

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_05.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardExactGramIntegralFrameClassesLeStatement
import Definitions.hex_df.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsExactGramFrameInTermClassStatement
import Definitions.hex_17.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameFixingIsometrySplitRowLatticeStatement
import Definitions.hex_d0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameTermCountSublatticeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FrCount
open GlobalTheory.LoopC.FrEqv
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem GlobalTheory.LoopC.FrCount.X_le_UUE {F : LFlag S r T} (G : LFlag S r T') {Λ : Submodule (𝓞 E) S.V}
    (hΛ : Submodule.span E (Λ : Set S.V) = ⊤) : Xsp F ≤ UUE Λ F G := by sorry

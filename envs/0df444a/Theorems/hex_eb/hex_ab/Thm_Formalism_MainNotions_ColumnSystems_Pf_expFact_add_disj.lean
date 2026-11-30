-- Prove2me | Theorems.hex_eb.hex_ab.Thm_Formalism_MainNotions_ColumnSystems_Pf_expFact_add_disj
-- name    : Formalism.MainNotions.ColumnSystems.Pf.expFact_add_disj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:12:48.423005+00:00
-- url     : https://prove2.me/theorems/ebab0d46-d714-4d4b-a1d1-a4772c6aef3a
-- title:
--   Pf: exp Fact add disj
-- statement:
--   The Pf construction uses the exp Fact add disj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/IoBlockSupported.lean#L72-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/IoBlockSupported.lean#L72-L78

import Definitions.hex_ef.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FtFockZeroLeft
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_19.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockSupported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {K : Type} [Field K] {σ : Type}

theorem Formalism.MainNotions.ColumnSystems.Pf.expFact_add_disj {A B : Set σ} (hAB : Disjoint A B) {a b : σ →₀ ℕ} (ha : (a.support : Set σ) ⊆ A)
    (hb : (b.support : Set σ) ⊆ B) : expFact (a + b) = expFact a * expFact b := by sorry

-- Prove2me | Theorems.hex_f6.hex_8f.Thm_Formalism_MainNotions_LemmaBAlt_range_pvec
-- name    : Formalism.MainNotions.LemmaBAlt.range_pvec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:31:15.730184+00:00
-- url     : https://prove2.me/theorems/f68f4986-ce6d-53c8-888b-34010f813601
-- title:
--   Lemma BAlt: range pvec
-- statement:
--   The Lemma BAlt construction uses the range pvec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/JointTypeLatticeSaturated.lean#L265-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/JointTypeLatticeSaturated.lean#L265-L274

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.LemmaBAlt.range_pvec (O : Type) [CommRing O] {N r K : ℕ} (LL : Letters (Fin N)) (B : Fin N → ℕ) :
    Set.range (pvec O r K LL B) = {G | ∃ (nu : Fin (N + 1) → Fin r → ℤ) (ka : Fin (N + 1) → Fin K → ℤ)
      (I' : ℤ → Finset (Fin r)) (I'' : ℤ → Finset (Fin K)), PairPath LL B nu ka ∧ IsSt nu I' ∧ IsSt ka I'' ∧
      G = PsiPl O nu I' * PsiTan O ka I''} := by sorry

-- Prove2me | Theorems.hex_f1.hex_94.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_prod_units
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.vEqK_prod_units
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:05:17.37907+00:00
-- url     : https://prove2.me/theorems/f19475c9-c5b2-4085-8c16-ec4f5598b105
-- title:
--   Pf: v Eq K prod units
-- statement:
--   The Pf construction uses the v Eq K prod units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L281-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L281-L283

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.vEqK_prod_units (hfr : IsFractionRing X.G.O X.G.Kf) (he : 0 < X.eO) {ι : Type*} (s : Finset ι)
    (f : ι → X.G.Kf) (h : ∀ i ∈ s, X.vEqK (f i) 0) : X.vEqK (∏ i ∈ s, f i) 0 := by sorry

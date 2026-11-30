-- Prove2me | Theorems.hex_f8.hex_61.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_cl
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_cl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:29:21.889996+00:00
-- url     : https://prove2.me/theorems/f861fa81-a307-583a-b03a-6b730ddf67af
-- title:
--   Pf: v Ge K cl
-- statement:
--   The Pf construction uses the v Ge K cl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L524-L536
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L524-L536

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_cl (v : X.Pl) (m : ℕ → X.G.Kf) (hm : ∀ l ∈ Icc 1 X.mm, X.vEqK (m l) (X.vm v l)) (j : ℕ)
    (hj : j ≤ X.mm) (l : ℕ) :
    X.vGeK (X.cl v m j l) ((clExp X.t X.G.P.r (X.G.P.lam0 v) (X.w v) j l : ℤ) : ℝ) := by sorry

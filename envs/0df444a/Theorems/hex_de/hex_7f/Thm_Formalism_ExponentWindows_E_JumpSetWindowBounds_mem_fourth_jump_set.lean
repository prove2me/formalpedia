-- Prove2me | Theorems.hex_de.hex_7f.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_mem_fourth_jump_set
-- name    : Formalism.ExponentWindows.E.JumpSetWindowBounds.mem_fourth_jump_set
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:36:53.840453+00:00
-- url     : https://prove2.me/theorems/de7f0ab3-9b20-4200-9105-753c7b0baf6d
-- title:
--   Jump Set Window Bounds: mem fourth jump set
-- statement:
--   The Jump Set Window Bounds construction uses the mem fourth jump set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ThmEFinal.lean#L186-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ThmEFinal.lean#L186-L193

import Mathlib
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_cb.hex_8b.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Rounding
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Definitions.hex_a7.hex_bb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.JumpSetWindowBounds
open PowerSeries

theorem Formalism.ExponentWindows.E.JumpSetWindowBounds.mem_fourth_jump_set {LL D : Type} [Field LL] [AddCommGroup D] [Module LL D] {ell g G₀ Sz η : ℕ}
    {kind : ℕ → Kind} {b : ℕ → ℕ} {s : ℕ} (hs : s < ell) {Fil : ℤ → Submodule LL D}
    (hJ : G.Jumps (kind s) G₀ Sz η (b s) Fil) {v z : ℤ} (hv : Fil v ≠ Fil (v + 1)) (h1 : 1 ≤ z)
    (hz : z ≤ g) : -v - z ∈ wideWindows ell g G₀ Sz η kind b := by sorry

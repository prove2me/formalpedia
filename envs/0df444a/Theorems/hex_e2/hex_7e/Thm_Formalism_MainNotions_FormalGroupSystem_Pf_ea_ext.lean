-- Prove2me | Theorems.hex_e2.hex_7e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_ext
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ea_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:25:06.083929+00:00
-- url     : https://prove2.me/theorems/e27e6e09-80a7-515c-8880-f4ec59d8a781
-- title:
--   Pf: ea ext
-- statement:
--   The Pf construction uses the ea ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EntryAOneParity.lean#L49-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EntryAOneParity.lean#L49-L78

import Definitions.hex_51.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AuxUOfFirstTheoremPlaceBound
import Definitions.hex_2b.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EntryAOneParity
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] {X : Sys p}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ea_ext (Y : Pend X) : ∃ (R' : Subring (ea_K Y)) (vp : ea_K Y), vp ^ (p ^ 2 - 1) = (p : ea_K Y) ∧
    Rp p (ea_K Y) vp ≤ R' ∧ (∀ x : ea_K Y, x ∈ R' ∨ x⁻¹ ∈ R') ∧
    ∀ x : Y.Kc, algebraMap Y.Kc (ea_K Y) x ∈ R' ↔ x ∈ Y.Oc := by sorry

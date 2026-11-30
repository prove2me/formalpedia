-- Prove2me | Theorems.hex_fb.hex_c1.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_eb_J_C_mul
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.eb_J_C_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:54:49.918689+00:00
-- url     : https://prove2.me/theorems/fbc175d6-618c-54c4-a7d1-15d9334b9541
-- title:
--   Pf: eb J C mul
-- statement:
--   The Pf construction uses the eb J C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EbWMapDomain.lean#L37-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EbWMapDomain.lean#L37-L46

import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Definitions.hex_2b.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EbWMapDomain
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
variable {σ κ τ τ' K : Type} [Field K]

theorem Formalism.MainNotions.FormalGroupSystem.Pf.eb_J_C_mul (F : MvPowerSeries σ K) (r : MvPolynomial τ K) (Q : MvPolynomial σ (MvPolynomial τ K)) :
    eb_J F (MvPolynomial.C r * Q) = r * eb_J F Q := by sorry

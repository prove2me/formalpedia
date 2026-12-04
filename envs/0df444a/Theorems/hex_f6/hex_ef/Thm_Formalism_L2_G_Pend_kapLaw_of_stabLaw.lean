-- Prove2me | Theorems.hex_f6.hex_ef.Thm_Formalism_L2_G_Pend_kapLaw_of_stabLaw
-- name    : Formalism.L2.G.Pend.kapLaw_of_stabLaw
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:16:35.307983+00:00
-- url     : https://prove2.me/theorems/f6ef7f3d-954d-5587-bd46-860a414ab8d7
-- title:
--   Pend: kap Law of stab Law
-- statement:
--   The Pend construction uses the kap Law of stab Law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceRepresentativesLaw.lean#L40-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceRepresentativesLaw.lean#L40-L69

import Definitions.hex_9a.hex_b8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceIffAdditiveMapsExist
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (_root_.Formalism.L2.G.Pend.K0 p) Kc] [Algebra X.G.Kf Kc]
variable (hfin : ∀ j c, (X.Lv.lev j c).FinClasses)
  (ThR : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) Kc)

theorem Formalism.L2.G.Pend.kapLaw_of_stabLaw (hp0 : (p : Kc) ≠ 0) (hS : StabLaw X Kc hfin ThR) :
    KapLaw X Kc (thFN X Kc hfin (thGeo X Kc hfin ThR)) := by sorry

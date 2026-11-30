-- Prove2me | Theorems.hex_f8.hex_aa.Thm_Formalism_MainNotions_Pf14_psi_ker_inj
-- name    : Formalism.MainNotions.Pf14.psi_ker_inj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:37:13.292288+00:00
-- url     : https://prove2.me/theorems/f8aa6279-39ec-5380-adb6-b9a83740f593
-- title:
--   Pf14: psi ker inj
-- statement:
--   The Pf14 construction uses the psi ker inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/ColSpanMap.lean#L143-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/ColSpanMap.lean#L143-L162

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_6b.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ColSpanMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G
variable {W : Type} [CommRing W]

theorem Formalism.MainNotions.Pf14.psi_ker_inj {r K : ℕ} (I : Ideal W) (A B : Fin r → Fin K → W)
    (h : LinearMap.ker (psi I A) = LinearMap.ker (psi I B)) (i : Fin r) (c : Fin K) :
    Ideal.Quotient.mk I (A i c) = Ideal.Quotient.mk I (B i c) := by sorry

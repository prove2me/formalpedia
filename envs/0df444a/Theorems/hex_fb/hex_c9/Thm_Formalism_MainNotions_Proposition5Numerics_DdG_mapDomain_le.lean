-- Prove2me | Theorems.hex_fb.hex_c9.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_mapDomain_le
-- name    : Formalism.MainNotions.Proposition5Numerics.DdG.mapDomain_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-11T05:49:29.817391+00:00
-- url     : https://prove2.me/theorems/fbc9fbe1-2972-5d16-a308-84ad182e12e0
-- title:
--   Dd G: map Domain le
-- statement:
--   The Dd G construction uses the map Domain le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDd.lean#L13-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDd.lean#L13-L34

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.Proposition5Numerics.DdG

theorem Formalism.MainNotions.Proposition5Numerics.DdG.mapDomain_le {α β : Type} (f : α → β) (mo : α →₀ ℕ) (b : β) (a0 : α)
    (h : ∀ a, f a = b → a = a0) : Finsupp.mapDomain f mo b ≤ mo a0 := by sorry

-- Prove2me | Theorems.hex_e8.hex_ca.Thm_Formalism_MainNotions_TestSideCounting_deg_map
-- name    : Formalism.MainNotions.TestSideCounting.deg_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:49:54.481208+00:00
-- url     : https://prove2.me/theorems/e8ca11b0-5ee2-5805-aee0-215437de8d89
-- title:
--   Test Side Counting: deg map
-- statement:
--   The Test Side Counting construction uses the deg map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/DvdOfCompl.lean#L61-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/DvdOfCompl.lean#L61-L83

import Definitions.hex_93.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_IsMultiHom
import Definitions.hex_df.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DvdOfCompl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
open Formalism.L2.G.Model (Nv)

theorem Formalism.MainNotions.TestSideCounting.deg_map {τ : Type} (mo : MonomialOrder τ) {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] (f : R →+* S)
    (P : MvPolynomial τ R) (h : mo.leadingCoeff P = 1) :
    mo.degree (map f P) = mo.degree P ∧ mo.leadingCoeff (map f P) = 1 := by sorry

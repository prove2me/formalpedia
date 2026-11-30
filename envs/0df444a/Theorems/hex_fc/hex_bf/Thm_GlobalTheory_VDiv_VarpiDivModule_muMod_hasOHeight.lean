-- Prove2me | Theorems.hex_fc.hex_bf.Thm_GlobalTheory_VDiv_VarpiDivModule_muMod_hasOHeight
-- name    : GlobalTheory.VDiv.VarpiDivModule.muMod_hasOHeight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:44:40.892668+00:00
-- url     : https://prove2.me/theorems/fcbf4a11-6c55-5844-8f29-ffc53e1a630d
-- title:
--   Varpi Div Module: mu Mod has OHeight
-- statement:
--   The Varpi Div Module construction uses the mu Mod has OHeight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DieuUnifDiagNotSurjective.lean#L106-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DieuUnifDiagNotSurjective.lean#L106-L106

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_6e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DieuUnifDiagNotSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Module Matrix
open GlobalTheory GlobalTheory.VDiv
variable (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] (S : Type) [CommRing S] [Algebra O S]
open GlobalTheory.VDiv.VarpiDivModule
variable {p O S}

theorem GlobalTheory.VDiv.VarpiDivModule.muMod_hasOHeight : (muMod p).HasOHeight 1 := by sorry

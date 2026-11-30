-- Prove2me | Theorems.hex_f0.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_Crv_Inhab_deg_twistLat
-- name    : GlobalTheory.CompanionTheory.Ar.Crv.Inhab.deg_twistLat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:41:33.812302+00:00
-- url     : https://prove2.me/theorems/f0d75cf3-d180-5e4b-923f-84fb57f4c3e7
-- title:
--   Inhab: deg twist Lat
-- statement:
--   The Inhab construction uses the deg twist Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsSplitGaussChars.lean#L489-L496
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsSplitGaussChars.lean#L489-L496

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped WithZero
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv
variable {K : Type} [Field K] (C : ACurve K)
open GlobalTheory.CompanionTheory.Ar.Crv.Inhab
variable (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module (RatFunc k) V]
  [FiniteDimensional (RatFunc k) V]
open Classical

theorem GlobalTheory.CompanionTheory.Ar.Crv.Inhab.deg_twistLat : deg (projLine k) (twistLat k V) = Module.finrank (RatFunc k) V := by sorry

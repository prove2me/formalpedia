-- Prove2me | Theorems.hex_de.hex_1a.Thm_GlobalTheory_SSRank_cpL_perm
-- name    : GlobalTheory.SSRank.cpL_perm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:35:06.415036+00:00
-- url     : https://prove2.me/theorems/de1a4708-7955-422c-b012-fe7b0736e6ae
-- title:
--   SSRank: cp L perm
-- statement:
--   The SSRank construction uses the cp L perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L114-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L114-L116

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SSRank
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial
attribute [instance] FRep.acg FRep.mod FRep.fd
variable {K : Type} [Field K] {Γ : Type} [Group Γ]

theorem GlobalTheory.SSRank.cpL_perm {L L' : List (Σ m : ℕ, Γ →* GL (Fin m) K)} (h : L.Perm L') (g : Γ) :
    cpL L g = cpL L' g := by sorry

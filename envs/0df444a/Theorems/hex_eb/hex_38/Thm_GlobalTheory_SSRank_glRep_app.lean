-- Prove2me | Theorems.hex_eb.hex_38.Thm_GlobalTheory_SSRank_glRep_app
-- name    : GlobalTheory.SSRank.glRep_app
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:23:57.096442+00:00
-- url     : https://prove2.me/theorems/eb384608-564f-57c5-817f-248afc6bb593
-- title:
--   SSRank: gl Rep app
-- statement:
--   The SSRank construction uses the gl Rep app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L118-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L118-L120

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

theorem GlobalTheory.SSRank.glRep_app {m : ℕ} (ρ : Γ →* GL (Fin m) K) (g : Γ) (v : Fin m → K) :
    glRep ρ g v = ((ρ g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).mulVec v := by sorry

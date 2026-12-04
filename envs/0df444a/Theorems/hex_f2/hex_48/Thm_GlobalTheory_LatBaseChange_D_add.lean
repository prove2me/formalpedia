-- Prove2me | Theorems.hex_f2.hex_48.Thm_GlobalTheory_LatBaseChange_D_add
-- name    : GlobalTheory.LatBaseChange.D_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:33.217942+00:00
-- url     : https://prove2.me/theorems/f248560b-fc79-517a-bd28-f2911b132b03
-- title:
--   Lat Base Change: D add
-- statement:
--   The Lat Base Change construction uses the D add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDescendsAlongFlatExtension.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDescendsAlongFlatExtension.lean#L33-L35

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ea.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDescendsAlongFlatExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct GlobalTheory.PerfdLat
open GlobalTheory GlobalTheory.LatBaseChange
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {f : A} {h : ℕ}
  {N : Submodule B (Fin h → B)} {L : Submodule A (Fin h → A)}
variable (hN : ∀ y : Fin h → B, algebraMap A B f • y ∈ N)
  (hL : ∀ x : Fin h → A, x ∈ L ↔ piMap (algebraMap A B) (Fin h) x ∈ N)
include hN hL

theorem GlobalTheory.LatBaseChange.D_add (a a' : L) (y y' : Fin h → B) : D hN hL (a + a') (y + y') = D hN hL a y + D hN hL a' y' := by sorry

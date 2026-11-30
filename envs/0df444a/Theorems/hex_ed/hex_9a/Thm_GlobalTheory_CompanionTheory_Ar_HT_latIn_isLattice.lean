-- Prove2me | Theorems.hex_ed.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_HT_latIn_isLattice
-- name    : GlobalTheory.CompanionTheory.Ar.HT.latIn_isLattice
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:11:38.710586+00:00
-- url     : https://prove2.me/theorems/ed9a64a3-c188-4b77-a25a-9811e5f81d1f
-- title:
--   HT: lat In is Lattice
-- statement:
--   The HT construction uses the lat In is Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsTotallyRealEvenNegPlacesLocalNorm.lean#L39-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsTotallyRealEvenNegPlacesLocalNorm.lean#L39-L57

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_b3.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FgInfRestrictScalarsOfIntegers
import Definitions.hex_7d.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsTotallyRealEvenNegPlacesLocalNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
open Module NumberField

theorem GlobalTheory.CompanionTheory.Ar.HT.latIn_isLattice : ∀ (C : Type) [Field C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] (hv : v.Integers O) (V : Type) [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V] (L : Submodule O V) (U : Submodule C V), L.FG → U ≤ Submodule.span C (L : Set V) → (latIn L U).IsLattice C := by sorry

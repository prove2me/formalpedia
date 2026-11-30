-- Prove2me | Theorems.hex_ff.hex_69.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_WedgeFrame__Multi_ne_zero_3529772161f9
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_WedgeFrame__Multi_ne_zero_3529772161f9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:26:28.638353+00:00
-- url     : https://prove2.me/theorems/ff693994-6153-4df5-b27b-b6a2b8fb1e9b
-- title:
--   P2 M Global Theory Companion Theory Ar Flat Wedge Frame  Multi ne zero 3529772161f9: P2 M Global Theory Companion Theory Ar Flat Wedge Frame  Multi ne zero 3529772161f9
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat Wedge Frame  Multi ne zero 3529772161f9 construction uses the P2 M Global Theory Companion Theory Ar Flat Wedge Frame  Multi ne zero 3529772161f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WedgeLatticeGenerator.lean#L10-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WedgeLatticeGenerator.lean#L10-L32

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_48.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLatticeGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_WedgeFrame__Multi_ne_zero_3529772161f9 {Ω E : Type} [Field Ω] [AddCommGroup E] [Module Ω E] {r : ℕ} {b : Fin r → E}
    (hb : LinearIndependent Ω b) : exteriorPower.ιMulti Ω r b ≠ 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«WedgeFrame».«ιMulti_ne_zero» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_WedgeFrame__Multi_ne_zero_3529772161f9

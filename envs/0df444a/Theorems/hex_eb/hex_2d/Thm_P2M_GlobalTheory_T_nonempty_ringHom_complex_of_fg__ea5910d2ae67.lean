-- Prove2me | Theorems.hex_eb.hex_2d.Thm_P2M_GlobalTheory_T_nonempty_ringHom_complex_of_fg__ea5910d2ae67
-- name    : P2M_GlobalTheory_T_nonempty_ringHom_complex_of_fg__ea5910d2ae67
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:49:45.341486+00:00
-- url     : https://prove2.me/theorems/eb2d26e6-829d-5b07-b176-b392a019c400
-- title:
--   P2 M Global Theory T nonempty ring Hom complex of fg  ea5910d2ae67: P2 M Global Theory T nonempty ring Hom complex of fg  ea5910d2ae67
-- statement:
--   The P2 M Global Theory T nonempty ring Hom complex of fg  ea5910d2ae67 construction uses the P2 M Global Theory T nonempty ring Hom complex of fg  ea5910d2ae67 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyRingHomComplexOfFgStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyRingHomComplexOfFgStatement.lean#L11-L12

import Mathlib
import Definitions.hex_23.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyRingHomComplexOfFg
import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_0b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyRingHomComplexOfFgStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_nonempty_ringHom_complex_of_fg__ea5910d2ae67 : ∀ (K : Type) [Field K] [CharZero K] (k : IntermediateField ℚ K), k.FG → Nonempty (k →+* ℂ) := by sorry

alias «GlobalTheory».«T».«nonempty_ringHom_complex_of_fg'» := P2M_GlobalTheory_T_nonempty_ringHom_complex_of_fg__ea5910d2ae67

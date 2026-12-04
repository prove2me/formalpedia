-- Prove2me | Theorems.hex_fc.hex_41.Thm_GlobalTheory_AdelicLattice_inclLat_smul
-- name    : GlobalTheory.AdelicLattice.inclLat_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:00:17.122898+00:00
-- url     : https://prove2.me/theorems/fc4136c5-9a64-55a5-8d8f-02e9c2efcd86
-- title:
--   Adelic Lattice: incl Lat smul
-- statement:
--   The Adelic Lattice construction uses the incl Lat smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLatticeQuotPrime.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLatticeQuotPrime.lean#L34-L36

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_a5.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSpec
import Definitions.hex_2a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLatticeQuotPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical
noncomputable section
open GlobalTheory GlobalTheory.AdelicLattice

theorem GlobalTheory.AdelicLattice.inclLat_smul (I : AutInst) (a : 𝓞 I.E) (x : I.L) :
    inclLat I (a • x) = Inhab.psi I.F I.E a • inclLat I x := by sorry

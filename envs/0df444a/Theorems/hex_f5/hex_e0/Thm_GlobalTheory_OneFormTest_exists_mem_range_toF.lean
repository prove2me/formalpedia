-- Prove2me | Theorems.hex_f5.hex_e0.Thm_GlobalTheory_OneFormTest_exists_mem_range_toF
-- name    : GlobalTheory.OneFormTest.exists_mem_range_toF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:20:42.784561+00:00
-- url     : https://prove2.me/theorems/f5e06c4f-3cfb-5b75-9be6-a6c693ec0bdd
-- title:
--   One Form Test: exists mem range to F
-- statement:
--   The One Form Test construction uses the exists mem range to F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMemRangeToF.lean#L170-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMemRangeToF.lean#L170-L193

import Mathlib
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne
import Definitions.hex_b4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantEuclideanComplex
import Definitions.hex_a3.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RationalRowTestKernel
import Definitions.hex_04.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemRangeToF
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open scoped InnerProductSpace Matrix
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.OneFormTest
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 T J : Type} [Fintype J] {F : DefFam K G Pl0 T J} (X : CxData F.amb)
variable {X}

theorem GlobalTheory.OneFormTest.exists_mem_range_toF {s : ℕ} (hF : F.Ok s) (hT : FormsTie X) (hg : ThroughGood X)
    (hr : GlobalTheory.IndefiniteRowSideFullHecke.RationalRowTestKernel.RowTest X) (t : T) (x : (F.R t).S.Forms) :
    ∃ z ∈ LinearMap.range ((F.R t).toF (F.lvl ⊥ 1) (X.Z t)), X.Θ t (X.jR t z) = X.Θ t (X.jR t x) := by sorry

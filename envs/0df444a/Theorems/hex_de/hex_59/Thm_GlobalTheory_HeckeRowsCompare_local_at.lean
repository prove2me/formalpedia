-- Prove2me | Theorems.hex_de.hex_59.Thm_GlobalTheory_HeckeRowsCompare_local_at
-- name    : GlobalTheory.HeckeRowsCompare.local_at
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:48:30.247372+00:00
-- url     : https://prove2.me/theorems/de59ff6b-e58b-5600-91b5-341016e41f3b
-- title:
--   Hecke Rows Compare: local at
-- statement:
--   The Hecke Rows Compare construction uses the local at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsPrimeIdemOfInert.lean#L327-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsPrimeIdemOfInert.lean#L327-L334

import Mathlib
import Definitions.hex_89.hex_ec.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_HeckeIntertwinersInert
import Definitions.hex_9f.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InertLocalIndices
import Definitions.hex_4b.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSplitProdRight
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_4e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPrimeIdemOfInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeRowsCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}

theorem GlobalTheory.HeckeRowsCompare.local_at (hC : R.Char F) {t : T} (i : IndefiniteRowSideFullHecke.InertLocalIndices.InertIx R t) :
    GlobalTheory.HkB.LocSplit (IndefiniteRowSideFullHecke.InertLocalIndices.levX R t) (locGrp D.sp.X' i.v) ∧
      (∀ k : IndefiniteRowSideFullHecke.InertLocalIndices.levX R t, (k : Bridge.Gf D.sp.X') ∈ locGrp D.sp.X' i.v →
        (levEnv D.sp.X' R.βX (R.datXt t)).χ k = 1) ∧
      ∀ x ∈ locGrp D.sp.X' i.v, ∃ B : Finset (Bridge.Gf D.sp.X'),
        Bridge.IsDC (IndefiniteRowSideFullHecke.InertLocalIndices.levX R t) x B ∧ ∀ b ∈ B, b ∈ locGrp D.sp.X' i.v := by sorry

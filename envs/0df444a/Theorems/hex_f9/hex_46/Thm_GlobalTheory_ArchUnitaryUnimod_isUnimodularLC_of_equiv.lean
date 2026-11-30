-- Prove2me | Theorems.hex_f9.hex_46.Thm_GlobalTheory_ArchUnitaryUnimod_isUnimodularLC_of_equiv
-- name    : GlobalTheory.ArchUnitaryUnimod.isUnimodularLC_of_equiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:26:01.453269+00:00
-- url     : https://prove2.me/theorems/f946f61b-6cf6-5d13-bbc3-25688f4c4e37
-- title:
--   Arch Unitary Unimod: is Unimodular LC of equiv
-- statement:
--   The Arch Unitary Unimod construction uses the is Unimodular LC of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ArchimedeanUnitaryGroupStabilisersUnimodular.lean#L179-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ArchimedeanUnitaryGroupStabilisersUnimodular.lean#L179-L202

import Mathlib
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_50.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ArchimedeanUnitaryGroupStabilisersUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicUnimod
  GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure
open Formalism.UG (UJ cT cT_mul)
open scoped TensorProduct NNReal
noncomputable section
open GlobalTheory GlobalTheory.ArchUnitaryUnimod

theorem GlobalTheory.ArchUnitaryUnimod.isUnimodularLC_of_equiv {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    (hG : IsUnimodularLC G) (e : G ≃ₜ* H) : IsUnimodularLC H := by sorry

-- Prove2me | Theorems.hex_ea.hex_a3.Thm_GlobalTheory_CompanionTheory_SaGen_ExLift_iB_eq_coord
-- name    : GlobalTheory.CompanionTheory.SaGen.ExLift.iB_eq_coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:13:04.152444+00:00
-- url     : https://prove2.me/theorems/eaa3273a-ecab-5220-bbb1-5f6e11059e01
-- title:
--   Ex Lift: i B eq coord
-- statement:
--   The Ex Lift construction uses the i B eq coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsContinuousLocalLift.lean#L118-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsContinuousLocalLift.lean#L118-L132

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_7c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsContinuousLocalLift
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.ExLift
variable {F E K : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [Field K] [Algebra F K]
  [TopologicalSpace K]

theorem GlobalTheory.CompanionTheory.SaGen.ExLift.iB_eq_coord [Module.Finite F E] (P : PlaceMap F K) {d : ℕ} (b : Module.Basis (Fin d) F E) (y : K ⊗[F] E) :
    iB P y = (Algebra.TensorProduct.basis (AF F) b).equivFun.symm
      (fun k => P.inj ((Algebra.TensorProduct.basis K b).equivFun y k)) := by sorry

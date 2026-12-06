-- Prove2me | Theorems.hex_e3.hex_15.Thm_GlobalTheory_Mem_Isom_IsoMat_conjSm_smul
-- name    : GlobalTheory.Mem.Isom.IsoMat.conjSm_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:46:29.696571+00:00
-- url     : https://prove2.me/theorems/e315c257-6d07-5937-9ef7-ce14a273674d
-- title:
--   Iso Mat: conj Sm smul
-- statement:
--   The Iso Mat construction uses the conj Sm smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GelfandOperatorCommutesIsometry.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GelfandOperatorCommutesIsometry.lean#L51-L52

import Mathlib
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_56.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowEq
import Definitions.hex_82.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GelfandOperatorCommutesIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Isom
open GlobalTheory.Mem.Isom.IsoMat
variable {D : D7} {V V' : HSp D} (I : IsoMat V V') {θ : InfF D}

theorem GlobalTheory.Mem.Isom.IsoMat.conjSm_smul (hθ : IsInfFam θ) (c : ℂ) (f : Module.End ℂ (GlobalTheory.Mem.AutSpace.SmFun θ V)) :
    I.conjSm hθ (c • f) = c • I.conjSm hθ f := by sorry

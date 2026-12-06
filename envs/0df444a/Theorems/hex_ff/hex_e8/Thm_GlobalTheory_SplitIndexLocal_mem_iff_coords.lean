-- Prove2me | Theorems.hex_ff.hex_e8.Thm_GlobalTheory_SplitIndexLocal_mem_iff_coords
-- name    : GlobalTheory.SplitIndexLocal.mem_iff_coords
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:14:48.970887+00:00
-- url     : https://prove2.me/theorems/ffe84697-c432-5bf6-8ade-87165c269363
-- title:
--   Split Index Local: mem iff coords
-- statement:
--   The Split Index Local construction uses the mem iff coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeIndexSplitPlaceEqProductLocal.lean#L202-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeIndexSplitPlaceEqProductLocal.lean#L202-L214

import Mathlib
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Definitions.hex_89.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMulInv
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeIndexSplitPlaceEqProductLocal
import Theorems.hex_e7.hex_5d.Thm_GlobalTheory_AdelicLatMove_gram_mul_inv
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_bc.hex_89.Thm_GlobalTheory_OrientedAdjoint_gram_mul_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke GlobalTheory.RawLift
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.SplitIndexLocal
open GlobalTheory.SplitHecke.Stab
open GlobalTheory.AdelicLatMove (mt_mul mt_one gram_mul_inv)
variable {D : D7} {e : AE D} {v : HeightOneSpectrum (𝓞 D.host.F)} {π : AE D →+* Fv D.host.F v} {W : HSp D}
  {β : GL (Fin W.rank) (Fv D.host.F v)}

theorem GlobalTheory.SplitIndexLocal.mem_iff_coords (he : IsSplitIdem D e) (hβ : Frame W e π β)
    (hd : ∀ y : Fin W.rank → AE D, (fun i => finPart D (cA D e * y i)) ∈ LamHat W ↔ ∀ j, IsInt (Ov D v)
      (((fun i => π (cA D (y i))) ᵥ* ((W.gram.map fun a => π (incA D a)) * β.1)) j))
    {g' : GA D W} (hg' : SuppAt e W g') {y : Fin W.rank → AE D} (hy : finV D W.rank y ∈ LamHat W) :
    finV D W.rank (mt W g' *ᵥ y) ∈ LamHat W ↔
      (∀ i, IsInt (Ov D v) (coordA π β (mt W g' *ᵥ y) i)) ∧ (∀ i, IsInt (Ov D v) (coordB W π β (mt W g' *ᵥ y) i)) := by sorry

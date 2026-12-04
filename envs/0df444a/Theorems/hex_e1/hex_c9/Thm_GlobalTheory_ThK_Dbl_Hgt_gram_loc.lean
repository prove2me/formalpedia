-- Prove2me | Theorems.hex_e1.hex_c9.Thm_GlobalTheory_ThK_Dbl_Hgt_gram_loc
-- name    : GlobalTheory.ThK.Dbl.Hgt.gram_loc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:11:30.449763+00:00
-- url     : https://prove2.me/theorems/e1c93301-cd68-5377-a083-5963a2533840
-- title:
--   Hgt: gram loc
-- statement:
--   The Hgt construction uses the gram loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HgtFin.lean#L61-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HgtFin.lean#L61-L131

import Mathlib
import Definitions.hex_13.hex_15.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtWitt
import Definitions.hex_b8.hex_71.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasFrame
import Definitions.hex_d7.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_MemKFinOfFrameIntegral
import Definitions.hex_54.hex_75.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_HasSatOfFamily
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInert
import Definitions.hex_a4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntAddConjEqOneOfBaseGood
import Definitions.hex_0c.hex_22.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtFin
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Hgt
open scoped Matrix TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.Doubling GlobalTheory.CompanionTheory.IwaDbl
open PositivityTheory.ThKH.Iwas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {v : Pl F}
omit [NumberField F]

theorem GlobalTheory.ThK.Dbl.Hgt.gram_loc {J : Matrix (Fin n) (Fin n) E} (hJ : J.det ≠ 0) {L : Submodule (𝓞 E) (Fin n → E)} (hL : L.FG)
    {I : E → Prop} (hI : ∀ z, I z → ∀ b : 𝓞 E, I (z * b)) (hd : ∀ y, y ∈ L ↔ ∀ x ∈ L, I (form σ J y x))
    {δ : E} (hδ : I δ) (hmax : ∀ z, I z → LocInt v (δ⁻¹ * z))
    (P : GL (Fin n) E) (h1 : ∀ j, ∃ s : 𝓞 F, s ∉ v.asIdeal ∧ algebraMap F E s • (fun i => P.1 i j) ∈ L)
    (h2 : ∀ x ∈ L, ∃ s : 𝓞 F, s ∉ v.asIdeal ∧ algebraMap F E s • ((P⁻¹).1 *ᵥ x) ∈ stdLattice E n) :
    ∃ G' : Matrix (Fin n) (Fin n) E, G' * (P.1ᵀ * J * P.1.map σ) = 1 ∧
      (∀ i j, LocInt v (δ⁻¹ * (P.1ᵀ * J * P.1.map σ) i j)) ∧ ∀ i j, LocInt v (δ * G' i j) := by sorry

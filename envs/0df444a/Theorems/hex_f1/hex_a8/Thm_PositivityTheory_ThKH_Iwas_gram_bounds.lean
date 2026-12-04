-- Prove2me | Theorems.hex_f1.hex_a8.Thm_PositivityTheory_ThKH_Iwas_gram_bounds
-- name    : PositivityTheory.ThKH.Iwas.gram_bounds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:14:12.654159+00:00
-- url     : https://prove2.me/theorems/f1a8c797-35a4-54ca-a63b-0b02fda5a48f
-- title:
--   Iwas: gram bounds
-- statement:
--   The Iwas construction uses the gram bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/IwasFrame.lean#L89-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/IwasFrame.lean#L89-L160

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_b8.hex_71.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasFrame
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Iwas
open scoped Matrix TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}

theorem PositivityTheory.ThKH.Iwas.gram_bounds (h : w.under (𝓞 F) = v) {B : Base F E} {W : Spc F E n} {r s : ℕ} (hW : W.IsSkew σ B r s)
    (P : GL (Fin n) E) (h1 : ∀ j, ∃ s : 𝓞 F, s ∉ v.asIdeal ∧ algebraMap F E s • (fun i => P.1 i j) ∈ W.L)
    (h2 : ∀ x ∈ W.L, ∃ s : 𝓞 F, s ∉ v.asIdeal ∧ algebraMap F E s • ((P⁻¹).1 *ᵥ x) ∈ stdLattice E n) :
    ∃ (δ : E) (G' : Matrix (Fin n) (Fin n) E), δ ≠ 0 ∧ G' * (P.1ᵀ * W.J * P.1.map σ) = 1 ∧
      (∀ i j, w.valuation E ((P.1ᵀ * W.J * P.1.map σ) i j) ≤ w.valuation E δ) ∧
      ∀ i j, w.valuation E (δ * G' i j) ≤ 1 := by sorry

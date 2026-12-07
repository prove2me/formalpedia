-- Prove2me | Theorems.hex_fd.hex_4e.Thm_GlobalTheory_IwEmb_closedEmb
-- name    : GlobalTheory.IwEmb.closedEmb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:09:05.997896+00:00
-- url     : https://prove2.me/theorems/fd4ef7b9-89e6-55dc-b55c-11da095c90c2
-- title:
--   Iw Emb: closed Emb
-- statement:
--   The Iw Emb construction uses the closed Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalClosedBis.lean#L286-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalClosedBis.lean#L286-L374

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_56.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalClosedBis
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IwEmb
open Matrix GlobalTheory.LeviElem Topology
variable {R0 A : Type} [CommRing R0] [CommRing A] [Algebra R0 A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
  {b : ℕ} {x y : Fin (b + 2) → A} {ι : Matrix (Fin (b + 2)) (Fin b) A} {Q : Matrix (Fin b ⊕ Fin 2) (Fin (b + 2)) A}

theorem GlobalTheory.IwEmb.closedEmb (c : A →ₐ[R0] A) (hc : Continuous c) (J : Matrix (Fin (b + 2)) (Fin (b + 2)) A)
    (J₁ : Matrix (Fin b) (Fin b) A) (hQP : Q * frame x y ι = 1) (m : Aˣ → UG c J₁ → UG c J)
    (hm : ∀ l g₀, (m l g₀).1.1 *ᵥ x = l.1 • x ∧ (m l g₀).1.1 *ᵥ y = c (l⁻¹).1 • y ∧ (m l g₀).1.1 * ι = ι * g₀.1.1) :
    IsClosed ((unipSub c J x ι : Subgroup (UG c J)) : Set (UG c J)) ∧
      IsClosedEmbedding (fun p : unipSub c J x ι × (Aˣ × UG c J₁) => (p.1 : UG c J) * m p.2.1 p.2.2) := by sorry

-- Prove2me | Theorems.hex_fd.hex_f9.Thm_GlobalTheory_UnipHermCover_cocompact_herm
-- name    : GlobalTheory.UnipHermCover.cocompact_herm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:10:42.520128+00:00
-- url     : https://prove2.me/theorems/fdf99d28-3ef8-52bb-b048-7220a17a5220
-- title:
--   Unip Herm Cover: cocompact herm
-- statement:
--   The Unip Herm Cover construction uses the cocompact herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneDecomposition.lean#L19-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneDecomposition.lean#L19-L79

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomain
import Definitions.hex_c4.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicVectorHermitianRankGeThreeIndefin
import Definitions.hex_1c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateAdditive
import Definitions.hex_2d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainExists
import Definitions.hex_59.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.UnipMass
noncomputable section
open GlobalTheory GlobalTheory.UnipHermCover

theorem GlobalTheory.UnipHermCover.cocompact_herm : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n n₁ : ℕ) (V : Spc F E n) (H : Plane E n n₁), (∀ i j, σ (V.J j i) = V.J i j) → form σ V.J H.x H.x = 0 → form σ V.J H.y H.y = 0 → form σ V.J H.x H.y = 1 → (∀ u, form σ V.J (H.ι *ᵥ u) H.x = 0 ∧ form σ V.J (H.ι *ᵥ u) H.y = 0) → (∀ v : Fin n → E, ∃ (s t : E) (u : Fin n₁ → E), v = s • H.x + H.ι *ᵥ u + t • H.y) → ∃ K : Set (unip σ V H), IsCompact K ∧ ∀ g : unip σ V H, ∃ γ : (ratU σ V.J).subgroupOf (unip σ V H), γ • g ∈ K := by sorry

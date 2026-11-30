-- Prove2me | Theorems.hex_e9.hex_92.Thm_GlobalTheory_FrameUnif_Tests_models_of_latModel
-- name    : GlobalTheory.FrameUnif.Tests.models_of_latModel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:57:16.894248+00:00
-- url     : https://prove2.me/theorems/e992921b-c1bd-45a1-a03e-e56e35c23ed2
-- title:
--   Tests: models of lat Model
-- statement:
--   The Tests construction uses the models of lat Model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ExistenceOfLattices/PowFourComplementaryModEight.lean#L74-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ExistenceOfLattices/PowFourComplementaryModEight.lean#L74-L118

import Mathlib
import Definitions.hex_eb.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NormConst
import Definitions.hex_e5.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PowFourComplementaryModEight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameUnif GlobalTheory.FrameUnif.Tests
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
open Classical

theorem GlobalTheory.FrameUnif.Tests.models_of_latModel {g : ℕ} {ty : Fin g → (E →+* ℂ)} {σ' : KA l →+* ℂ} (F : FamilyUnif Xo σ' ty)
    (Ψ : Finset (E →+* ℂ)) (hΨ : ∀ τ, τ ∈ Ψ ↔ τ (H.rt : E) = H.rt0)
    (hcm : ∀ τ : E →+* ℂ, τ ∈ Ψ ↔ ComplexEmbedding.conjugate τ ∉ Ψ)
    (Gm : Matrix (Fin r) (Fin r) E) (hG : ∀ a b, cc (Gm a b) = Gm b a) (hdet : Gm.det ≠ 0)
    (hrk : r = Dw.p + Dw.q)
    (hsig : ∀ τ : Ψ, ∃ P : Matrix (Fin r) (Fin r) ℂ, P.det ≠ 0 ∧
      gram τ.1 Gm P = Matrix.diagonal fun a : Fin r => ((sgn Dw.q (a : ℕ) : ℝ) : ℂ))
    (ξ₀ : E) (hξ : cc ξ₀ = -ξ₀) (hξ0 : ξ₀ ≠ 0) (hneg : ∀ τ ∈ Ψ, (τ ξ₀).im < 0)
    (hL : ∀ i, LatModel l Ψ Gm ξ₀ Dw.q (F.Di i)) :
    ∃ M : ModelsOf F r, ModelBase M ∧ NegXi M := by sorry

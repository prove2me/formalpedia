-- Prove2me | Theorems.hex_e0.hex_37.Thm_GlobalTheory_BigNZ_exists_I_ne_zero_at
-- name    : GlobalTheory.BigNZ.exists_I_ne_zero_at
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:05:40.923615+00:00
-- url     : https://prove2.me/theorems/e037ff52-5807-5e4d-9673-8030b622488c
-- title:
--   Big NZ: exists I ne zero at
-- statement:
--   The Big NZ construction uses the exists I ne zero at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsINeZeroKind.lean#L223-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsINeZeroKind.lean#L223-L253

import Mathlib
import Definitions.hex_69.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLagrModelOfIsLin
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BigNZ
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField MeasureTheory Filter Topology
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'}

theorem GlobalTheory.BigNZ.exists_I_ne_zero_at (hM : IsMatched B G X om om' R Rf) (hc : OneConst B G X om om' R Rf) (hco : Coinv B G X om om' Rf)
    {l : ((Fin a × Fin (a + a') → AF F) → ℂ) →ₗ[ℂ] ℂ} (hla : l ∈ (adeleClass F).adm _)
    (hl : ∀ Φ ∈ schA F _, l Φ = G.M.I om Φ 1)
    (hrat : ∀ γ ∈ ratU σ G.W.J, ∀ Φ ∈ schA F _, thetaSum F (om (1, γ) Φ) = thetaSum F Φ) {v : Pl F} (hv : v ∈ X.T)
    (hloc : ∀ k ∈ UAt σ G.W (evFin F v), ∀ φ ∈ SB _, ∃ φ₁ ∈ SB _, Acts (evFin F v) (om (1, k)) φ φ₁)
    (hsa : ∀ s : UA σ G.W.J, (mat s).det = 1 → s ∈ closure {x | ∃ γ ∈ ratU σ G.W.J, ∃ k ∈ UAt σ G.W (evFin F v), x = γ * k})
    {H : Set (UA σ G.W.J)} (hH : ∀ x, ∃ s, ∃ g ∈ H, (mat s).det = 1 ∧ x = s * g) :
    ∃ f ∈ G.M.Pol B.ψ B.emb, ∃ φ, IsFinPart G.M X.T φ ∧ ∃ g ∈ H, G.M.I om (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) g ≠ 0 := by sorry

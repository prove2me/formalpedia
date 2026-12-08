-- Prove2me | Theorems.hex_fc.hex_56.Thm_Formalism_L2_Col_roundEv_exists_emb_iff
-- name    : Formalism.L2.Col.roundEv_exists_emb_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T04:39:15.93658+00:00
-- url     : https://prove2.me/theorems/fc5650ff-ac75-59b3-b920-0bfd85fe7bcd
-- title:
--   Col: round Ev exists emb iff
-- statement:
--   The Col construction uses the round Ev exists emb iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValRat.lean#L164-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValRat.lean#L164-L176

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_73.hex_9a.Def_Formalism_LocalToGlobal_Columns_TiedValRat
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}

theorem Formalism.L2.Col.roundEv_exists_emb_iff (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
    (lam : X.Tau → DomWeight n) (L : DecoSet X.E n ST SG → Submodule (𝓞 X.E) (Sp X.E n)) (Λ : LevFam X.E X.K n SG)
    (h : (formGSD (roundPk X lam L) Λ).Ok) (φ : (formGSD (roundPk X lam L) Λ).Cl → FrS X σ₀ n → ℂ) :
    (∃ x, (roundEv σ₀ hσ lam L Λ).emb x = φ) ↔
      φ ∈ (roundEv σ₀ hσ lam L Λ).Fi ∧ ∀ c, ∃ P ∈ RatSpanG σ₀ lam, φ c = fnOf _ (shiftOf lam) 1 P := by sorry

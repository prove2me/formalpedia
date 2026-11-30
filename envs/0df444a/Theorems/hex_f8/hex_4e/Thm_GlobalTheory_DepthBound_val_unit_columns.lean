-- Prove2me | Theorems.hex_f8.hex_4e.Thm_GlobalTheory_DepthBound_val_unit_columns
-- name    : GlobalTheory.DepthBound.val_unit_columns
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:52:45.175131+00:00
-- url     : https://prove2.me/theorems/f84e2728-9be1-5eeb-a969-5ddf12236894
-- title:
--   Depth Bound: val unit columns
-- statement:
--   The Depth Bound construction uses the val unit columns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ValLeOfMemSpan.lean#L339-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ValLeOfMemSpan.lean#L339-L424

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_03.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DofIterSmulDir
import Definitions.hex_72.hex_59.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MapDofIterate
import Definitions.hex_3b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BilinPartEigenMemRange
import Definitions.hex_6d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NabValColumnsCongr
import Definitions.hex_ef.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffProdLeadingMinors
import Definitions.hex_16.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumProdNabValLeadingMinors
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumProdNabValLeadingMinorsOfColumnJets
import Definitions.hex_da.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValLeOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FamGerm
open GlobalTheory GlobalTheory.DepthBound

theorem GlobalTheory.DepthBound.val_unit_columns {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O] {F : Type} [Field F]
    [CharZero F] [Algebra R F] (v : AddValuation F (WithTop ℚ)) (B : FB R d O) (h : PS F 2 d)
    (hh : B.IsCanonGauge F h) (w0 a : O) (p k : ℕ) (hp' : p.Prime) (hp : ¬ IsUnit (p : TWO.Ov v)) (ω : PS R 1 d)
    (hω : FB.toK F ω = FB.expS F (ev (n := 1) ![B.actK F a] (B.hL F h w0) - (p : F) • B.hL F h w0))
    {T : Type} [Fintype T] [DecidableEq T] {rk : T → ℕ} (τ : T → O →+* TWO.Ov v)
    (e : (Σ t, Fin (rk t)) → Fin d → TWO.Ov v)
    (he : ∀ l, (dAct F B a).mulVec (fun i => (e l i : F)) = (τ l.1 a : F) • fun i => (e l i : F))
    (Z : T → Prop) (hZ : ∀ t, Z t → IsUnit (τ t a)) (lam : (Σ t, Fin (rk t)) → Fin d → TWO.Ov v)
    (hlam : ∀ l l', ∑ s, lam l s * e l' s = if l = l' then 1 else 0)
    {n : ℕ} (S : Finset (Fin n)) (col : ∀ t, Fin (rk t) → Fin n) (m : ∀ t, Fin (rk t) → ℕ)
    (hcol : ∀ t, Function.Injective (col t))
    (hS : ∀ t i, Z t → col t i ∈ S) (hm : ∀ t, ¬ Z t → ∀ s, m t s = 0)
    (hD : ∑ t, ∑ s : Fin (rk t), m t s * (s.val + 1) < p) :
    ∃ (g : Fin n → PS F 1 d) (nb : Fin n → ℕ), (∀ b mo, 0 ≤ v (coeff mo (g b))) ∧
      ∑ b, nb b = ∑ t, ∑ s : Fin (rk t), m t s * (s.val + 1) ∧ ∀ f : Fin n → PS F 1 d,
      (∀ b ∈ S, ∀ mo : Fin 1 × Fin d →₀ ℕ, mo.degree ≤ nb b → coeff mo (f b) = coeff mo (g b)) →
      v (∑ mo ∈ (minorsP F col m).support, (minorsP F col m).coeff mo * ∏ b ∈ S,
        B.nabVal F h w0 (k * p) (ev (n := 1) ![B.actK F a] (f b) * FB.toK F ω ^ k) (fun l i => (e l i : F))
          (MvPolynomial.monomial (colM mo b) 1)) = 0 := by sorry

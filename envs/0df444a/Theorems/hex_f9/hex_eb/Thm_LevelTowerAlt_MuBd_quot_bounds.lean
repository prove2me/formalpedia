-- Prove2me | Theorems.hex_f9.hex_eb.Thm_LevelTowerAlt_MuBd_quot_bounds
-- name    : LevelTowerAlt.MuBd.quot_bounds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:05:02.938787+00:00
-- url     : https://prove2.me/theorems/f9eb16a3-94da-55f8-be2c-9641cd8ac6d5
-- title:
--   Mu Bd: quot bounds
-- statement:
--   The Mu Bd construction uses the quot bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/SubmatrixGram.lean#L207-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/SubmatrixGram.lean#L207-L247

import Mathlib
import Definitions.hex_6e.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PGramDetSandwich
import Definitions.hex_15.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LoewnerDetBound
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_f3.hex_ff.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SubmatrixGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Asymptotics
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.NineStatements
open scoped ComplexOrder
open LevelTowerAlt LevelTowerAlt.MuBd
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {l : Filter V} {L E : V → ℝ}
local notation "𝟙" => (fun _ => (1 : ℝ))

theorem LevelTowerAlt.MuBd.quot_bounds {j N : ℕ} (hj : j ≤ N) (hN : 0 < N) {t₀ : V} (hl : l ≤ 𝓝 t₀) {R : V → ℝ}
    (hR : ∀ᶠ t in l, Real.exp 1 ≤ R t) (hE : 𝟙 =O[l] E)
    {S : V → Matrix (Fin N) (Fin N) ℂ} (hS : ∀ p q, ContDiffAt ℝ 1 (fun t => S t p q) t₀)
    (h0 : Function.Injective (S t₀).mulVec)
    {H : V → Matrix (Fin N) (Fin N) ℂ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hH : ∀ᶠ t in l, (H t).PosDef ∧ ((H t)⁻¹ - (c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef ∧
      (((C * R t : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - (H t)⁻¹).PosSemidef)
    (hd : ∀ p q, ∀ᶠ t in l, DifferentiableAt ℝ (fun s => H s p q) t)
    (hD : ∀ p q, fderiv ℝ (fun s => H s p q) =O[l] E)
    (hG : ∀ᶠ t in l, ((S t)ᴴ * H t * S t).PosDef) :
    Gr l (fun t => Real.log (R t)) (fun t => R t ^ N * E t) (fun t =>
      (Real.log ((S t)ᴴ * H t * S t).det.re -
        Real.log (((S t)ᴴ * H t * S t).submatrix (headIdx hj) (headIdx hj)).det.re) / 2) ∧
    ∃ B : ℝ, ∀ᶠ t in l, quotNormSq hj ((S t)ᴴ * H t * S t) ≤ B := by sorry

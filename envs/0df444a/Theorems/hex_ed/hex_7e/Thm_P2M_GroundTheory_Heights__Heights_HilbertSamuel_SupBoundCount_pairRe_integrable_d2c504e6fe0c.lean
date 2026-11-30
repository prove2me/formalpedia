-- Prove2me | Theorems.hex_ed.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_pairRe_integrable_d2c504e6fe0c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_pairRe_integrable_d2c504e6fe0c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:34:46.779542+00:00
-- url     : https://prove2.me/theorems/ed7e6145-da81-52de-9f3b-815c0b1a07ec
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count pair Re integrable d2c504e6fe0c: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count pair Re integrable d2c504e6fe0c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count pair Re integrable d2c504e6fe0c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count pair Re integrable d2c504e6fe0c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L179-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L179-L185

import Mathlib
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_41.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSupBoundBlock
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_pairRe_integrable_d2c504e6fe0c (d : HSMBlockDatum D K ι Ω) (n : ℕ) {f f' : MRing ι}
    (hf : IsMultiHomog f (blockDeg d.k₀ n)) (hf' : IsMultiHomog f' (blockDeg d.k₀ n)) :
    Integrable (fun x => pairRe d.A n f f' (blockPt d x)) d.dV ∧
      Integrable (fun x => pairRe d.A n f f' (conjPt (blockPt d x))) d.dV := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«pairRe_integrable» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_pairRe_integrable_d2c504e6fe0c

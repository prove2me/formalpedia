-- Prove2me | Theorems.hex_e9.hex_88.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreRelLift_dehomLoc_mk_b2fc5ebbf1ca
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreRelLift_dehomLoc_mk_b2fc5ebbf1ca
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:22:43.186751+00:00
-- url     : https://prove2.me/theorems/e988b66a-fbff-5079-8e76-2b009a63b660
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Rel Lift dehom Loc mk b2fc5ebbf1ca: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Rel Lift dehom Loc mk b2fc5ebbf1ca
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Rel Lift dehom Loc mk b2fc5ebbf1ca construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Rel Lift dehom Loc mk b2fc5ebbf1ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreRelLift.lean#L120-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreRelLift.lean#L120-L123

import Mathlib
import Definitions.hex_a9.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreRelLift
import Definitions.hex_e9.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreRelLift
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreRelLift
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (ℓ : ℕ)
variable {y c ℓ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreRelLift_dehomLoc_mk_b2fc5ebbf1ca (T : Submonoid (MRingOver (ZMod ℓ) ι)) (hT : ∀ t ∈ T, dehomMod y c ℓ t = 1)
    (m : MRingOver (ZMod ℓ) ι ⧸ GenOnFibres.idealOver y (ZMod ℓ)) (t : T) :
    dehomLoc T hT (LocalizedModule.mk m t) = dehomQuot y c ℓ m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreRelLift».«dehomLoc_mk» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreRelLift_dehomLoc_mk_b2fc5ebbf1ca

-- Prove2me | Theorems.hex_f4.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cmon_mem_of_mul_8f3e727b0397
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cmon_mem_of_mul_8f3e727b0397
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:14:29.822491+00:00
-- url     : https://prove2.me/theorems/f47e90b1-268a-5b1f-aa15-92e75167130e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres cmon mem of mul 8f3e727b0397: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres cmon mem of mul 8f3e727b0397
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres cmon mem of mul 8f3e727b0397 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres cmon mem of mul 8f3e727b0397 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L247-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L247-L252

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (S : Type) [CommRing S]
variable {y S}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cmon_mem_of_mul_8f3e727b0397 {T : Submonoid (MRingOver S ι)} {c : ∀ k, ι k} {e1 e2 : K → ℕ}
    (h1 : MvPolynomial.map (Int.castRingHom S) (cmon c e1) ∈ T)
    (h2 : MvPolynomial.map (Int.castRingHom S) (cmon c e2) ∈ T) :
    MvPolynomial.map (Int.castRingHom S) (cmon c (e1 + e2)) ∈ T := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenOnFibres».«cmon_mem_of_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cmon_mem_of_mul_8f3e727b0397

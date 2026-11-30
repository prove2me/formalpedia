-- Prove2me | Theorems.hex_f5.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_exists_pow_mem_4a8e2710d7d3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_exists_pow_mem_4a8e2710d7d3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:17:21.281131+00:00
-- url     : https://prove2.me/theorems/f5ea255f-d2b8-5aed-920d-f034840e34ed
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite exists pow mem 4a8e2710d7d3: P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite exists pow mem 4a8e2710d7d3
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite exists pow mem 4a8e2710d7d3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite exists pow mem 4a8e2710d7d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L258-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L258-L295

import Mathlib
import Definitions.hex_60.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAvoidFormFinite
import Definitions.hex_aa.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreRepresentatives
import Definitions.hex_ce.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAvoidFormFinite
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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_exists_pow_mem_4a8e2710d7d3 {S : Set (MRingOver ℂ ι)} {G : MRingOver ℂ ι}
    (hcone : ∀ z : (Σ k, ι k) → ℂ, (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → (∀ s ∈ S, eval z s = 0) → eval z G ≠ 0) :
    ∃ r : ℕ, ∀ c : (∀ k, ι k), monomial (spike c (fun _ => r)) (1 : ℂ) ∈ Ideal.span (insert G S) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AvoidFormFinite».«exists_pow_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_exists_pow_mem_4a8e2710d7d3

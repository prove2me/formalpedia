-- Prove2me | Theorems.hex_e3.hex_18.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_cmp_mul_feb7f813f612
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_cmp_mul_feb7f813f612
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:10:33.975158+00:00
-- url     : https://prove2.me/theorems/e318a9fc-ac5e-5235-9a90-7cda2839bcd1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite cmp mul feb7f813f612: P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite cmp mul feb7f813f612
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite cmp mul feb7f813f612 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite cmp mul feb7f813f612 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L156-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L156-L210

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
open Classical

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_cmp_mul_feb7f813f612 {q : MRingOver ℂ ι} {d : K → ℕ} (hq : IsMultiHomog q d) (D : K → ℕ)
    (p : MRingOver ℂ ι) : cmp D (p * q) = if d ≤ D then cmp (D - d) p * q else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AvoidFormFinite».«cmp_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_cmp_mul_feb7f813f612

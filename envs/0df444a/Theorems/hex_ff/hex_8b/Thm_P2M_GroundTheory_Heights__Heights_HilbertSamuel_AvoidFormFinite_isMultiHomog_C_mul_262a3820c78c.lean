-- Prove2me | Theorems.hex_ff.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_isMultiHomog_C_mul_262a3820c78c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_isMultiHomog_C_mul_262a3820c78c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:15:10.819214+00:00
-- url     : https://prove2.me/theorems/ff8be159-3d7e-4f9f-b4a8-290198832111
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite is Multi Homog C mul 262a3820c78c: P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite is Multi Homog C mul 262a38
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite is Multi Homog C mul 262a3820c78c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite is Multi Homog C mul 262a3820c78c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L89-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L89-L94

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_isMultiHomog_C_mul_262a3820c78c {f : MRingOver ℂ ι} {a : K → ℕ} (hf : IsMultiHomog f a) (c : ℂ) :
    IsMultiHomog (C c * f) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AvoidFormFinite».«isMultiHomog_C_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_isMultiHomog_C_mul_262a3820c78c

-- Prove2me | Theorems.hex_f7.hex_47.Thm_P2M_GroundTheory_Automorphic_ratForm_sum_left__a5a9b4d2ada0
-- name    : P2M_GroundTheory_Automorphic_ratForm_sum_left__a5a9b4d2ada0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:13:19.297128+00:00
-- url     : https://prove2.me/theorems/f747e2a5-f017-52a8-9a5c-9a779124c1dc
-- title:
--   P2 M Ground Theory Automorphic rat Form sum left  a5a9b4d2ada0: P2 M Ground Theory Automorphic rat Form sum left  a5a9b4d2ada0
-- statement:
--   The P2 M Ground Theory Automorphic rat Form sum left  a5a9b4d2ada0 construction uses the P2 M Ground Theory Automorphic rat Form sum left  a5a9b4d2ada0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean#L302-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean#L302-L311

import Mathlib
import Definitions.hex_83.hex_75.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Reconstruction
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι E}
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
omit [DecidableEq ι]

theorem P2M_GroundTheory_Automorphic_ratForm_sum_left__a5a9b4d2ada0 {ι' : Type*} (θ : K) (s : Finset ι') (v : ι' → ι → K ⊗[K] E)
    (y : ι → K ⊗[K] E) : ratForm H θ (∑ i ∈ s, v i) y = ∑ i ∈ s, ratForm H θ (v i) y := by sorry

alias «GroundTheory».«Automorphic».«ratForm_sum_left'» := P2M_GroundTheory_Automorphic_ratForm_sum_left__a5a9b4d2ada0

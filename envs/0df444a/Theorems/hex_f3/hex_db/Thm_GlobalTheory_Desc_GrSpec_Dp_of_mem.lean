-- Prove2me | Theorems.hex_f3.hex_db.Thm_GlobalTheory_Desc_GrSpec_Dp_of_mem
-- name    : GlobalTheory.Desc.GrSpec.Dp_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T16:57:10.747232+00:00
-- url     : https://prove2.me/theorems/f3db9e47-8eeb-56af-a248-383b8eb3fe72
-- title:
--   Gr Spec: Dp of mem
-- statement:
--   The Gr Spec construction uses the Dp of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiAlgebraMap.lean#L250-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiAlgebraMap.lean#L250-L251

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_d1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiAlgebraMap
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial HomogeneousLocalization
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.GrSpec
variable {R F : Type} [CommRing R] [Field F] {c₀ : R →+* F} {N : ℕ → Set F}
variable (hN : GradedFam c₀ N)

theorem GlobalTheory.Desc.GrSpec.Dp_of_mem {k : ℕ} {b : F} (hb : b ∈ N k) : Dp hN k b = Proj.basicOpen (piece hN) (hel hN k b hb) := by sorry

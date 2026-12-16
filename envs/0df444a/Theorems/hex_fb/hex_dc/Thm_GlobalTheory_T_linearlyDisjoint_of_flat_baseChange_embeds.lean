-- Prove2me | Theorems.hex_fb.hex_dc.Thm_GlobalTheory_T_linearlyDisjoint_of_flat_baseChange_embeds
-- name    : GlobalTheory.T.linearlyDisjoint_of_flat_baseChange_embeds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:32:00.296896+00:00
-- url     : https://prove2.me/theorems/fbdcb824-19ea-546e-b4ba-a6b3a6106594
-- title:
--   T: linearly Disjoint of flat base Change embeds
-- statement:
--   The T construction uses the linearly Disjoint of flat base Change embeds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearlyDisjointOfFlatBaseChangeEmbedsStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearlyDisjointOfFlatBaseChangeEmbedsStatement.lean#L11-L12

import Mathlib
import Definitions.hex_01.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearlyDisjointOfFlatBaseChangeEmbeds
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_6b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearlyDisjointOfFlatBaseChangeEmbedsStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.linearlyDisjoint_of_flat_baseChange_embeds : ∀ (R R₁ K L : Type) [CommRing R] [CommRing R₁] [CommRing K] [CommRing L] [Algebra R R₁] [Algebra R K] [Module.Flat R R₁] (θ : K →+* L) (c : R₁ →+* L), (∀ (n : ℕ) (u : Fin n → K) (r : Fin n → R₁), ∑ j, c (r j) * θ (u j) = 0 → ∑ j, u j ⊗ₜ[R] r j = 0) → LinDisj (algebraMap R K) c θ := by sorry

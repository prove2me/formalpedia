-- Prove2me | Theorems.hex_e3.hex_a6.Thm_GlobalTheory_LocM_MapComp_head_le_iff
-- name    : GlobalTheory.LocM.MapComp.head_le_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:26:35.963637+00:00
-- url     : https://prove2.me/theorems/e3a62075-5e6e-5c8b-8783-93fac8e24fdf
-- title:
--   Map Comp: head le iff
-- statement:
--   The Map Comp construction uses the head le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RingHomExtValuationSubring.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RingHomExtValuationSubring.lean#L81-L84

import Mathlib
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_a9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingHomExtValuationSubring
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.LieLocBasis GlobalTheory.ShFam.EigLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (IsUnivChart sp)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.MapComp
attribute [local instance] Over.cartesianMonoidalCategory
variable {k N N' : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup N'] [Module k N'] {m : ℕ}

theorem GlobalTheory.LocM.MapComp.head_le_iff {r : ℕ} {d d' : Fin m → N} :
    (head r d' : Submodule k N) ≤ head r d ↔ ∀ i : Fin m, (i : ℕ) < r → d' i ∈ (head r d : Submodule k N) := by sorry

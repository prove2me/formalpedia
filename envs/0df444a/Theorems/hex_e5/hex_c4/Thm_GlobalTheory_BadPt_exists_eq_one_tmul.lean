-- Prove2me | Theorems.hex_e5.hex_c4.Thm_GlobalTheory_BadPt_exists_eq_one_tmul
-- name    : GlobalTheory.BadPt.exists_eq_one_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:45:37.915051+00:00
-- url     : https://prove2.me/theorems/e5c498d7-52e9-50f9-a079-0d6066ecbc59
-- title:
--   Bad Pt: exists eq one tmul
-- statement:
--   The Bad Pt construction uses the exists eq one tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisibleBaseChangeCharP.lean#L18-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisibleBaseChangeCharP.lean#L18-L42

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_ed.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeBijectiveOfPEqZero
import Definitions.hex_42.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleBaseChangeCharP
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BadPt

theorem GlobalTheory.BadPt.exists_eq_one_tmul {R K M : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] [AddCommGroup M] [Module R M] [Module.Finite R M] (y : K ⊗[R] M)
    (hy : ∀ δ : M →ₗ[R] R, LinearMap.liftBaseChange K (Algebra.linearMap R K ∘ₗ δ) y ∈ (1 : Submodule R K)) :
    ∃ m : M, y = 1 ⊗ₜ m := by sorry

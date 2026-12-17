-- Prove2me | Theorems.hex_f6.hex_1e.Thm_GlobalTheory_BadPt_FinTower_isTangent_iff
-- name    : GlobalTheory.BadPt.FinTower.isTangent_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:37:48.854922+00:00
-- url     : https://prove2.me/theorems/f61ea137-f661-5346-9d3a-49f160849c3a
-- title:
--   Fin Tower: is Tangent iff
-- statement:
--   The Fin Tower construction uses the is Tangent iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisibleBaseChangeCharP.lean#L52-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisibleBaseChangeCharP.lean#L52-L66

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_ed.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeBijectiveOfPEqZero
import Definitions.hex_42.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleBaseChangeCharP
import Theorems.hex_7a.hex_f4.Thm_GlobalTheory_ArcQ_NormalForm_isTangent_iff
import Theorems.hex_66.hex_a8.Thm_GlobalTheory_KS_SquareField_isTangent_iff
import Theorems.hex_b0.hex_e6.Thm_GlobalTheory_PowLie_isTangent_iff
import Theorems.hex_8a.hex_fe.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_isTangent_iff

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
variable {p : ℕ} {R : Type} [CommRing R] {Γ : PDivGroup p R} {G : Over (Sp R)} [GrpObj G]

theorem GlobalTheory.BadPt.FinTower.isTangent_iff (s : FinTower Γ G) (n : ℕ) (ψ : Γ.A n →ₐ[R] DualNumber R) :
    IsTangent (spOver ψ ≫ s.y n) ↔ ∀ a, (ψ a).fst = Coalgebra.counit a := by sorry

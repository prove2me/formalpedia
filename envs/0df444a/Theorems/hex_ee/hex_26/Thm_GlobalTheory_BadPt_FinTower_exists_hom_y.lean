-- Prove2me | Theorems.hex_ee.hex_26.Thm_GlobalTheory_BadPt_FinTower_exists_hom_y
-- name    : GlobalTheory.BadPt.FinTower.exists_hom_y
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:43:15.008592+00:00
-- url     : https://prove2.me/theorems/ee261cd9-9d4a-54f5-a299-1c8afc026eb5
-- title:
--   Fin Tower: exists hom y
-- statement:
--   The Fin Tower construction uses the exists hom y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisibleInclusionCompatibleTowers.lean#L28-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisibleInclusionCompatibleTowers.lean#L28-L52

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_47.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleInclusionCompatibleTowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BadPt GlobalTheory.BadPt.FinTower
variable {p : ℕ} {R : Type} [CommRing R] {Γ Δ : PDivGroup p R} {G G₁ : Over (Sp R)} [GrpObj G] [GrpObj G₁]

theorem GlobalTheory.BadPt.FinTower.exists_hom_y (s : FinTower Γ G) (s₁ : FinTower Δ G₁) (f : G ⟶ G₁) [IsMonHom f] :
    ∃ g : Γ ⟶ Δ, ∀ n, spOver (g.app n : Δ.A n →ₐ[R] Γ.A n) ≫ s₁.y n = s.y n ≫ f := by sorry

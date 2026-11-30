-- Prove2me | Theorems.hex_f6.hex_66.Thm_GlobalTheory_ZJ_GenericInv_exists_scal_mul_inv
-- name    : GlobalTheory.ZJ.GenericInv.exists_scal_mul_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:34:05.492007+00:00
-- url     : https://prove2.me/theorems/f6664bad-f3d2-530a-9ad8-16ccde796736
-- title:
--   Generic Inv: exists scal mul inv
-- statement:
--   The Generic Inv construction uses the exists scal mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/GenericInvariantsGeneratedByRatios.lean#L259-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/GenericInvariantsGeneratedByRatios.lean#L259-L296

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearMapEqZeroOfOneTmulMemRange
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_a4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericInvariantsGeneratedByRatios
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericInv
open SplitPull
open scoped TensorProduct

theorem GlobalTheory.ZJ.GenericInv.exists_scal_mul_inv {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] {G : Over (Sp R)} [GrpObj G]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] (C : Charts G.left)
    [IsAffineHom (pullback.fst G.hom (Out.jK R))] {a} (h₁ : ⊤ ≤ eSec G ⁻¹ᵁ C.W a) (V : G.left.Opens)
    (x : Γ(G.left, V))
    (H : ∀ (Y : Over (Sp (FractionRing R))) (k g : Y ⟶ (Over.pullback (Out.jK R)).obj G),
      Charts.InK (H := (Over.pullback (Out.jK R)).obj G) (C.pull (pullback.fst G.hom (Out.jK R))) a k →
      ∀ h h', ((k * g).left.appLE (pullback.fst G.hom (Out.jK R) ⁻¹ᵁ V) ⊤ h').hom
          (((pullback.fst G.hom (Out.jK R)).app V).hom x) =
        (g.left.appLE (pullback.fst G.hom (Out.jK R) ⁻¹ᵁ V) ⊤ h).hom
          (((pullback.fst G.hom (Out.jK R)).app V).hom x)) :
    ∃ b : R, b ≠ 0 ∧ ∀ (Y : Over (Sp R)) (k g : Y ⟶ G), C.InK a k → ∀ h h',
      Out.scal Y.hom b * (((k * g).left.appLE V ⊤ h').hom x - (g.left.appLE V ⊤ h).hom x) = 0 := by sorry

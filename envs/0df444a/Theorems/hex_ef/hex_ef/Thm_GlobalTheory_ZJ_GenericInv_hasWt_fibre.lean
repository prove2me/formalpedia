-- Prove2me | Theorems.hex_ef.hex_ef.Thm_GlobalTheory_ZJ_GenericInv_hasWt_fibre
-- name    : GlobalTheory.ZJ.GenericInv.hasWt_fibre
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:34:00.551424+00:00
-- url     : https://prove2.me/theorems/efefa998-9794-5455-b583-b2270223cf15
-- title:
--   Generic Inv: has Wt fibre
-- statement:
--   The Generic Inv construction uses the has Wt fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/GenericInvariantsGeneratedByRatios.lean#L298-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/GenericInvariantsGeneratedByRatios.lean#L298-L324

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

theorem GlobalTheory.ZJ.GenericInv.hasWt_fibre {R K : Type} [CommRing R] [Field K] {G : Over (Sp R)} [GrpObj G] (C : Charts G.left)
    (ψ : CommRingCat.of R ⟶ CommRingCat.of K) [IsAffineHom (pullback.fst G.hom (Spec.map ψ))]
    {a} (h₁ : ⊤ ≤ eSec G ⁻¹ᵁ C.W a) {V : G.left.Opens} {x : Γ(G.left, V)} {b : R} (hb : ψ.hom b ≠ 0)
    (H : ∀ (Y : Over (Sp R)) (k g : Y ⟶ G), C.InK a k → ∀ h h',
      Out.scal Y.hom b * (((k * g).left.appLE V ⊤ h').hom x - (g.left.appLE V ⊤ h).hom x) = 0)
    {d : ℕ} {c : Fin d → C.Cl} {i : splitTorus (Sp K) (Fin d → ℤ) ⟶ (Over.pullback (Spec.map ψ)).obj G}
    (hT : Charts.Torus (H := (Over.pullback (Spec.map ψ)).obj G) (C.pull (pullback.fst G.hom (Spec.map ψ))) c i) :
    HasWt i (pullback.fst G.hom (Spec.map ψ) ⁻¹ᵁ V) (((pullback.fst G.hom (Spec.map ψ)).app V).hom x) 0 := by sorry

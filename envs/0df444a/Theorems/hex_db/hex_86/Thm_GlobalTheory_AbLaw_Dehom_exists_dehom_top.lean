-- Prove2me | Theorems.hex_db.hex_86.Thm_GlobalTheory_AbLaw_Dehom_exists_dehom_top
-- name    : GlobalTheory.AbLaw.Dehom.exists_dehom_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:34:24.749839+00:00
-- url     : https://prove2.me/theorems/db86ade9-5f8c-464d-aed7-5d1e6d84ca36
-- title:
--   Dehom: exists dehom top
-- statement:
--   The Dehom construction uses the exists dehom top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsDehomogenisationTwistedChart.lean#L127-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsDehomogenisationTwistedChart.lean#L127-L171

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_8d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_TwistedSectionsLocaliseToChartsStatement
import Definitions.hex_1b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsDehomogenisationTwistedChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.Dehom
open SecOn
variable {Y : Scheme.{0}} {M H : LB Y} {V : Y.Opens}
variable {R : Type} [CommRing R] (f : Y ⟶ Spec (CommRingCat.of R)) {ι : Type} (s : ι → LB.Sec H)
  (hx : OperatorsCommute (ι := ι) (A := fun t => SecOnR f (tw M H t) V)
    fun i t => SecOnR.mulSec f M t (s i) V)
  (i : ι) (h : V ≤ nonzeroLocus (s i)) (r : ι → Γ(Y, V))
  (hr : ∀ j k, rs Y (inf_le_right : V ⊓ H.U k ≤ H.U k) ((s j).f k) =
    rs Y (inf_le_left : V ⊓ H.U k ≤ V) (r j) * rs Y (inf_le_right : V ⊓ H.U k ≤ H.U k) ((s i).f k))

theorem GlobalTheory.AbLaw.Dehom.exists_dehom_top
    (hx : ∀ V : Y.Opens, OperatorsCommute (ι := ι) (A := fun t => SecOnR f (tw M H t) V)
      fun i t => SecOnR.mulSec f M t (s i) V)
    (i : ι) (h : V ≤ nonzeroLocus (s i)) (r : ι → Γ(Y, V))
    (hr : ∀ j k, rs Y (inf_le_right : V ⊓ H.U k ≤ H.U k) ((s j).f k) =
      rs Y (inf_le_left : V ⊓ H.U k ≤ V) (r j) *
        rs Y (inf_le_right : V ⊓ H.U k ≤ H.U k) ((s i).f k))
    (h₁ : ∀ (t : ℤ) (a : SecOnR f (tw M H t) ⊤), SecOnR.restrict f _ (le_top : V ≤ ⊤) a = 0 →
      ∃ k : ℕ, xProd R {i} ^ k • GrSum.of (hx ⊤) t a = 0)
    (h₂ : ∀ (t : ℤ) (y : SecOnR f (tw M H t) V), ∃ (k : ℕ) (t' : ℤ) (a : SecOnR f (tw M H t') ⊤),
      GrSum.of (hx V) t' (SecOnR.restrict f _ le_top a) = xProd R {i} ^ k • GrSum.of (hx V) t y) :
    ∃ ε : GrSum (hx ⊤) →ₛₗ[MvPolynomial.eval₂Hom (cst f V) r] SecOn (tw M H 0) V,
      Function.Surjective ε ∧
      (∀ n, ∀ y ∈ GrSum.grading (hx ⊤) n, ε y = 0 →
        ∃ k : ℕ, (MvPolynomial.X i : MvPolynomial ι R) ^ k • y = 0) ∧
      ∀ a : SecOn (tw M H 0) ⊤,
        ε (GrSum.of (hx ⊤) 0 (SecOnR.of f _ ⊤ a)) = SecOn.restrict _ le_top a := by sorry

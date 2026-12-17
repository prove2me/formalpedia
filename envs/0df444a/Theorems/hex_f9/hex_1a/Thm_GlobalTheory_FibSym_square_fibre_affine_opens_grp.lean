-- Prove2me | Theorems.hex_f9.hex_1a.Thm_GlobalTheory_FibSym_square_fibre_affine_opens_grp
-- name    : GlobalTheory.FibSym.square_fibre_affine_opens_grp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:43:23.815646+00:00
-- url     : https://prove2.me/theorems/f91ab885-e33c-5bf1-a663-ee374fabcfba
-- title:
--   Fib Sym: square fibre affine opens grp
-- statement:
--   The Fib Sym construction uses the square fibre affine opens grp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerMatrixTransposeEqAtPolarizedPoint.lean#L30-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerMatrixTransposeEqAtPolarizedPoint.lean#L30-L47

import Mathlib
import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResV
import Definitions.hex_7a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallField
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_83.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerMatrixTransposeEqAtPolarizedPoint
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KS GlobalTheory.KS.Sym
noncomputable section
open GlobalTheory GlobalTheory.FibSym

theorem GlobalTheory.FibSym.square_fibre_affine_opens_grp (K : Type) [Field K] (P₀ : Out.PolAV (Sp K)) (R : Type) [CommRing R]
    (x₀ : R →+* K) (G : Over (Sp R)) [GrpObj G] [IsSeparated G.hom] (m : P₀.A.left ⟶ G.left)
    (h : IsGrpPullback P₀.A G (spMap x₀) m) :
    (∃ m₂ : (P₀.A ⊗ P₀.A).left ⟶ (G ⊗ G).left, IsSquare m m₂ ∧
      m₂ ≫ (fst G G * snd G G).left = (fst P₀.A P₀.A * snd P₀.A P₀.A).left ≫ m ∧
      m₂ ≫ (G ⊗ G).hom = (P₀.A ⊗ P₀.A).hom ≫ spMap x₀) ∧ IsSeparated P₀.A.hom ∧
    IsPullback (fst P₀.A P₀.A).left (snd P₀.A P₀.A).left P₀.A.hom P₀.A.hom ∧
    (∀ W : G.left.Opens, IsAffineOpen W → IsAffineOpen (m ⁻¹ᵁ W)) ∧
    ∀ W W' : G.left.Opens, IsAffineOpen W → IsAffineOpen W' → IsAffineOpen (W ⊓ W') := by sorry

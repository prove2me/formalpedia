-- Prove2me | Theorems.hex_f6.hex_8c.Thm_GlobalTheory_FlatRow_EigLocal_exists_smul_eq_zero
-- name    : GlobalTheory.FlatRow.EigLocal.exists_smul_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:34:39.977933+00:00
-- url     : https://prove2.me/theorems/f68c3b21-2d5c-57a0-bf43-1c83aa7e3d96
-- title:
--   Eig Local: exists smul eq zero
-- statement:
--   The Eig Local construction uses the exists smul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLieEigenbasisOfLocalizationsAtPrime.lean#L105-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLieEigenbasisOfLocalizationsAtPrime.lean#L105-L114

import Mathlib
import Definitions.hex_9c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FibreIff
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_03.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLieEigenbasisOfLocalizationsAtPrime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9b.hex_44.Thm_GlobalTheory_DenseFibreIso_exists_smul_eq_zero
import Theorems.hex_60.hex_08.Thm_GlobalTheory_GenericEq_exists_smul_eq_zero
import Theorems.hex_38.hex_58.Thm_GlobalTheory_KTrivSpread_exists_smul_eq_zero
import Theorems.hex_dc.hex_9d.Thm_GlobalTheory_SS_DefectZero_exists_smul_eq_zero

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.FlatRow
open GlobalTheory GlobalTheory.FlatRow GlobalTheory.FlatRow.EigLocal
open GlobalTheory.Serre

theorem GlobalTheory.FlatRow.EigLocal.exists_smul_eq_zero {R O : Type} [CommRing R] [CommRing O] {A : Over (Sp R)} [GrpObj A] [IsCommMonObj A]
    [Smooth A.hom] (a : OAct O A) (p : Ideal R) [p.IsPrime] (w : Lie a)
    (h : spMap (Chart.dualMapR (algebraMap R (Localization.AtPrime p))) ≫ w.hom.left =
      spMap (Chart.dualMapR (algebraMap R (Localization.AtPrime p))) ≫ (1 : epsR R ⟶ A).left) :
    ∃ q ∉ p, q • w = 0 := by sorry

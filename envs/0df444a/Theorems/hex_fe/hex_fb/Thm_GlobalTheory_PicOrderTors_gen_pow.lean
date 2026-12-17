-- Prove2me | Theorems.hex_fe.hex_fb.Thm_GlobalTheory_PicOrderTors_gen_pow
-- name    : GlobalTheory.PicOrderTors.gen_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:00:05.683559+00:00
-- url     : https://prove2.me/theorems/fefb5e55-b5ee-5c13-9522-6978274013ba
-- title:
--   Pic Order Tors: gen pow
-- statement:
--   The Pic Order Tors construction uses the gen pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowLineBundleGeneratingSection.lean#L29-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowLineBundleGeneratingSection.lean#L29-L62

import Mathlib
import Definitions.hex_d2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticZeroDimensionalFiniteStatement
import Definitions.hex_8f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealInverseBoundedIndexStatement
import Definitions.hex_75.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassGroupTorsionPrincipalPowerStatement
import Definitions.hex_63.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsZeroDivisorStatement
import Definitions.hex_fc.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsPrincipalDivisorStatement
import Definitions.hex_d2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsAddDivisorStatement
import Definitions.hex_34.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorEqOfSectionsEqStatement
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_36.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSmoothFunctionCInfAt
import Definitions.hex_47.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMixedLinearRoot
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_f7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowLineBundleGeneratingSection
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open scoped ENNReal Classical
open MvPolynomial GlobalTheory.ArInt
open CategoryTheory AlgebraicGeometry GlobalTheory GlobalTheory.Mean4O GlobalTheory.HermLB
open GlobalTheory.Points ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.Cartier.CartierDiv
open GlobalTheory GlobalTheory.PicOrderTors

theorem GlobalTheory.PicOrderTors.gen_pow : ∀ (k : Type) [CommRing k] (k' : Type) [CommRing k'] [IsDomain k'] [Algebra k k'],
    IsArithVar (spMap (algebraMap k k')) 0 → ∀ (B : LB (Sp k')), B.IsLB →
      ∃ e : ℕ, 0 < e ∧ ∃ t : LB.Gen (lbPow B e), t.IsGen := by sorry

-- Prove2me | Theorems.hex_df.hex_41.Thm_GlobalTheory_KeyConst_value_spAct
-- name    : GlobalTheory.KeyConst.value_spAct
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:18:46.649907+00:00
-- url     : https://prove2.me/theorems/df410c53-8dcc-5ec7-81c7-b2aa32e87ded
-- title:
--   Key Const: value sp Act
-- statement:
--   The Key Const construction uses the value sp Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsRescale.lean#L84-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsRescale.lean#L84-L106

import Mathlib
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_2b.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_GenMain
import Definitions.hex_d5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaLawSymplecticNormalForm
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ValueAtNormalForm
import Definitions.hex_0e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ProdCompEqOfFiniteFamily
import Definitions.hex_e2.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInNormalAt
import Definitions.hex_c3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRescale
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyConst

theorem GlobalTheory.KeyConst.value_spAct {g c N : ℕ} {ka : ∀ (K : Type) [Field K] [CharZero K], KeyIn K → Kˣ} (hk : KaRuleK g c N ka)
    (n n' k k' : Fin g → ℤ) (U V : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (hU : ∀ (x : KeyIn ℂ) (h : x.P.g = g) (τ : Matrix (Fin x.P.g) (Fin x.P.g) ℂ),
        NormalAt x τ 1 (fun i => (n (i.cast h) : ℂ) / 2) (fun i => (n' (i.cast h) : ℂ) / 2) 1 →
        (ka ℂ x : ℂ) = U (τ.submatrix (Fin.cast h.symm) (Fin.cast h.symm)))
    (hV : ∀ (x : KeyIn ℂ) (h : x.P.g = g) (τ : Matrix (Fin x.P.g) (Fin x.P.g) ℂ),
        NormalAt x τ 1 (fun i => (k (i.cast h) : ℂ) / 2) (fun i => (k' (i.cast h) : ℂ) / 2) 1 →
        (ka ℂ x : ℂ) = V (τ.submatrix (Fin.cast h.symm) (Fin.cast h.symm)))
    (sp : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (hsp : sp ∈ Matrix.symplecticGroup (Fin g) ℤ)
    (hL : ThetaLaw g sp n n' k k') (τ : Matrix (Fin g) (Fin g) ℂ) (x : KeyIn ℂ) (h : x.P.g = g)
    (hx : NormalAt x (τ.submatrix (Fin.cast h) (Fin.cast h)) 1 (fun i => (n (i.cast h) : ℂ) / 2)
      (fun i => (n' (i.cast h) : ℂ) / 2) 1) :
    U τ = V (Key.Chi.spAct sp τ) := by sorry

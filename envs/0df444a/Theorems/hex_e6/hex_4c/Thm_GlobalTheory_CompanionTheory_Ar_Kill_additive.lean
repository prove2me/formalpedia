-- Prove2me | Theorems.hex_e6.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Kill_additive
-- name    : GlobalTheory.CompanionTheory.Ar.Kill.additive
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:05:08.131454+00:00
-- url     : https://prove2.me/theorems/e64c0beb-ebb0-58ad-8df0-f13070017bde
-- title:
--   Kill: additive
-- statement:
--   The Kill construction uses the additive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AlphaKernelDerivativeVanishes.lean#L564-L632
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AlphaKernelDerivativeVanishes.lean#L564-L632

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
import Definitions.hex_1a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalModuleActionLawsStatement
import Definitions.hex_66.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiplicationByPFactorsFrobeniusStatement
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Definitions.hex_ac.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowerSeriesPowPFrobeniusStatement
import Definitions.hex_a3.hex_19.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaKernelDerivativeVanishes
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Kill
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.DerivEndo
variable {R : Type} [CommRing R] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]

theorem GlobalTheory.CompanionTheory.Ar.Kill.additive {p : ℕ} (hp : p ≠ 0) (F : Fin d → PS R 2 d) (hF : ∀ i, constantCoeff (F i) = 0) (u : Fin d → R)
    (g : PS R 2 d) (ph φ : PS R 3 d) (V : Pt R 1 d) (hV : ∀ i, constantCoeff (V i) = 0)
    (hu : (lin V 1).mulVec u = 0) (hg : ev (n := 1) ![0, pt R d 0] g = 1)
    (hph : ev (n := 2) ![0, pt R d 0, pt R d 1] ph = 1)
    (hid : ev (n := 3) ![pt R d 0, pt R d 1] g * ev (n := 3) ![pt R d 0, pt R d 2] g *
        ev (n := 3) ![comp1 V (pt R d 0), pt R d 1, pt R d 2] ph =
      ev (n := 3) ![pt R d 0, ptPow R d p 1, ptPow R d p 2] φ *
        ev (n := 3) ![pt R d 0, addOf F (pt R d 1) (pt R d 2)] g) :
    ev (n := 2) ![pt R d 0] (∑ i, C (u i) * ev (n := 1) ![0, pt R d 0] (pderiv R ((0 : Fin 2), i) g)) +
        ev (n := 2) ![pt R d 1] (∑ i, C (u i) * ev (n := 1) ![0, pt R d 0] (pderiv R ((0 : Fin 2), i) g)) =
      ev (n := 2) ![ptPow R d p 0, ptPow R d p 1]
          (∑ i, C (u i) * ev (n := 2) ![0, pt R d 0, pt R d 1] (pderiv R ((0 : Fin 3), i) φ)) +
        ev (n := 2) ![addOf F (pt R d 0) (pt R d 1)]
          (∑ i, C (u i) * ev (n := 1) ![0, pt R d 0] (pderiv R ((0 : Fin 2), i) g)) := by sorry

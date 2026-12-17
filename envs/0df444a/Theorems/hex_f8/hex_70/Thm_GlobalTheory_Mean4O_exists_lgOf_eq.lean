-- Prove2me | Theorems.hex_f8.hex_70.Thm_GlobalTheory_Mean4O_exists_lgOf_eq
-- name    : GlobalTheory.Mean4O.exists_lgOf_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:46:31.24315+00:00
-- url     : https://prove2.me/theorems/f8707dfa-4197-59a7-9fb5-ad935ca1ff9a
-- title:
--   Mean4 O: exists lg Of eq
-- statement:
--   The Mean4 O construction uses the exists lg Of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootMetricFinitelyManyPlaces.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootMetricFinitelyManyPlaces.lean#L38-L44

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_e8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WLeOneOfIsIntegral
import Definitions.hex_b8.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootMetricFinitelyManyPlaces
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_d8.hex_1a.Thm_GlobalTheory_ModelSum_HasModel_sum
import Theorems.hex_d8.hex_36.Thm_GlobalTheory_ProjVar_Var_HasVal_sum
import Theorems.hex_c1.hex_5c.Thm_GlobalTheory_ThetaModelGroup_RegAt_sum
import Theorems.hex_94.hex_49.Thm_GlobalTheory_ZH_FrameNorm_Reg_sum
import Theorems.hex_46.hex_40.Thm_GlobalTheory_ZH_PowSec_Reg_sum
import Theorems.hex_21.hex_bd.Thm_GlobalTheory_ZH_SecValue_ValM_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : Model Xo c β}
  {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e)

theorem GlobalTheory.Mean4O.exists_lgOf_eq (y : AlgPt Y.Y) :
    ∃ (G : (Sym E →₀ ℤ) → AlgebraicClosure F) (κ : ∀ v : HeightOneSpectrum (𝓞 F), TrueGeo.Ext v → ℝ)
      (S : ∀ v : HeightOneSpectrum (𝓞 F), TrueGeo.Ext v → (resP v).Prime → Sym E → ℝ),
      (∀ w v ε (hp : (resP v).Prime), lgOf Y w v ε y =
        Real.log (ε.w (G w)) + κ v ε * w.sum fun a n => (n : ℝ) * S v ε hp a) ∧
      ∀ v ε hp a, letterOf Dw a.2.2 = none → S v ε hp a = 0 := by sorry

-- Prove2me | Theorems.hex_e9.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_OntoDef_exists_vanBd_of_mem_extVanZ
-- name    : GlobalTheory.CompanionTheory.Ar.OntoDef.exists_vanBd_of_mem_extVanZ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T21:18:59.024667+00:00
-- url     : https://prove2.me/theorems/e9502351-5cd6-52b6-9091-d9f27ab9359b
-- title:
--   Onto Def: exists van Bd of mem ext Van Z
-- statement:
--   The Onto Def construction uses the exists van Bd of mem ext Van Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ExistsVanBdOfMemExtVanZ.lean#L140-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ExistsVanBdOfMemExtVanZ.lean#L140-L145

import Mathlib
import Definitions.hex_a7.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BarCompSubsetClosure
import Definitions.hex_c6.hex_ed.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsVanBdOfMemExtVanZ
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OntoDef
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0 GlobalTheory.CompHS
open GlobalTheory.AllWt (secZ exOf)
open GlobalTheory.FlagMod (FlagCover)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {Y : Model Xo c (RingHom.id c.F)} (X : FlagCover Y)
variable {X} {e : Ix Dw → ℤ}

theorem GlobalTheory.CompanionTheory.Ar.OntoDef.exists_vanBd_of_mem_extVanZ {la : AllWt.Weight Dw} {f : secZ Xo c (exOf Dw la 0)}
    (hf : f.1 ∈ extVanZ X (exOf Dw la 0)) (Z : Comp Xo c) :
    ∃ s ∈ vanBd X Z la, restr le_top s = sec₀ X Z _ f := by sorry

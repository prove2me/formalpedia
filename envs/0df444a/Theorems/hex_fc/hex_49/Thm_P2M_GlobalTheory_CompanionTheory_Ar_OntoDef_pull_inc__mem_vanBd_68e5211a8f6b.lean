-- Prove2me | Theorems.hex_fc.hex_49.Thm_P2M_GlobalTheory_CompanionTheory_Ar_OntoDef_pull_inc__mem_vanBd_68e5211a8f6b
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_OntoDef_pull_inc__mem_vanBd_68e5211a8f6b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:34:11.455054+00:00
-- url     : https://prove2.me/theorems/fc4938a2-a58a-5b01-8491-759209e40810
-- title:
--   P2 M Global Theory Companion Theory Ar Onto Def pull inc  mem van Bd 68e5211a8f6b: P2 M Global Theory Companion Theory Ar Onto Def pull inc  mem van Bd 68e5211a8f6b
-- statement:
--   The P2 M Global Theory Companion Theory Ar Onto Def pull inc  mem van Bd 68e5211a8f6b construction uses the P2 M Global Theory Companion Theory Ar Onto Def pull inc  mem van Bd 68e5211a8f6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ExistsVanBdOfMemExtVanZ.lean#L128-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ExistsVanBdOfMemExtVanZ.lean#L128-L130

import Mathlib
import Definitions.hex_a7.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BarCompSubsetClosure
import Definitions.hex_c6.hex_ed.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsVanBdOfMemExtVanZ
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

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

theorem P2M_GlobalTheory_CompanionTheory_Ar_OntoDef_pull_inc__mem_vanBd_68e5211a8f6b {la : AllWt.Weight Dw} {s : H0 (flagStr X) (X.LL (exOf Dw la 0)) ⊤}
    (hs : s ∈ vanOut X (exOf Dw la 0)) (Z : Comp Xo c) : H0.pull (inc₀ X Z) le_top s ∈ vanBd X Z la := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«OntoDef».«pull_inc₀_mem_vanBd» := P2M_GlobalTheory_CompanionTheory_Ar_OntoDef_pull_inc__mem_vanBd_68e5211a8f6b

-- Prove2me | Theorems.hex_ef.hex_0b.Thm_GlobalTheory_ConstLat_RegJ_regAt_of_isIntegral
-- name    : GlobalTheory.ConstLat.RegJ.regAt_of_isIntegral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:00:26.276603+00:00
-- url     : https://prove2.me/theorems/ef0bd607-7feb-5a4e-add8-50899b8ab62a
-- title:
--   Reg J: reg At of is Integral
-- statement:
--   The Reg J construction uses the reg At of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondLatticeRegularAtP.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondLatticeRegularAtP.lean#L11-L13

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_45.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondLatticeRegularAtP
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.RegJ
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.ConstLat.RegJ.regAt_of_isIntegral (V : Cover Y) (x : V.X) {f : V.X.functionField} (hf : IsIntegral ℤ f) : RegAt x f := by sorry

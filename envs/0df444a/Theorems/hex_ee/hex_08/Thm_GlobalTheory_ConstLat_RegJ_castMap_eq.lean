-- Prove2me | Theorems.hex_ee.hex_08.Thm_GlobalTheory_ConstLat_RegJ_castMap_eq
-- name    : GlobalTheory.ConstLat.RegJ.castMap_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:55:05.075615+00:00
-- url     : https://prove2.me/theorems/ee089877-52cc-5f03-a183-565248b81191
-- title:
--   Reg J: cast Map eq
-- statement:
--   The Reg J construction uses the cast Map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondLatticeRegularAtP.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondLatticeRegularAtP.lean#L41-L43

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_45.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondLatticeRegularAtP
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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

theorem GlobalTheory.ConstLat.RegJ.castMap_eq {N : ℕ} {K : Type} [Field K] (κ : F →+* K) (J : Matrix (Fin N) (Fin N) ℤ) :
    J.map (Int.castRingHom K) = (J.map (Int.castRingHom F)).map κ := by sorry

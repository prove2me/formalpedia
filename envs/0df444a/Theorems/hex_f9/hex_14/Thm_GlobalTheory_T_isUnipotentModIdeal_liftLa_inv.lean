-- Prove2me | Theorems.hex_f9.hex_14.Thm_GlobalTheory_T_isUnipotentModIdeal_liftLa_inv
-- name    : GlobalTheory.T.isUnipotentModIdeal_liftLa_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T15:03:17.467887+00:00
-- url     : https://prove2.me/theorems/f914363a-b1f4-5244-9f73-595671e49b27
-- title:
--   T: is Unipotent Mod Ideal lift La inv
-- statement:
--   The T construction uses the is Unipotent Mod Ideal lift La inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnipotentModIdealLiftLaInvStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnipotentModIdealLiftLaInvStatement.lean#L10-L11

import Mathlib
import Definitions.hex_7e.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnipotentModIdealLiftLaInv
import Definitions.hex_c5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapGeSubKapBase
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnipotentModIdealLiftLaInvStatement
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open GlobalTheory.LevDesc (move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isUnipotentModIdeal_liftLa_inv : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (I : Ideal (𝓞 E)) («γ» : LevelAut Dw l), l.Mb ≤ I → UnipAt I «γ» → ∃ m : ℕ, ∀ x : Dw.La, ((liftLa «γ»⁻¹ - 1) ^ m) x ∈ I • (⊤ : Submodule (𝓞 E) Dw.La) := by sorry

-- Prove2me | Theorems.hex_f0.hex_da.Thm_ALCS_ZeroClassProof_x_le
-- name    : ALCS.ZeroClassProof.x_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:40.063776+00:00
-- url     : https://prove2.me/theorems/f0da069e-3085-5810-bbac-43bfdd2ff03a
-- title:
--   Zero Class Proof: x le
-- statement:
--   The Zero Class Proof construction uses the x le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ZeroClass.lean#L272-L275
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ZeroClass.lean#L272-L275

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
public import Definitions.hex_b3.hex_ec.Def_ALCS_ZeroClass
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open scoped BigOperators
variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
open ALCS
open ALCS.ZeroClassProof
variable (S : ALCS 𝕜 X U ∞)

theorem ALCS.ZeroClassProof.x_le (n : ℕ) : ‖x S n‖ ≤ ‖S.Φ (h S n)‖ := by sorry

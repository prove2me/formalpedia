-- Prove2me | Theorems.hex_f4.hex_57.Thm_BSLambda_LLL_card_nbr_two_one_le_D21
-- name    : BSLambda.LLL.card_nbr_two_one_le_D21
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T01:08:34.724597+00:00
-- url     : https://prove2.me/theorems/f4575120-c9a0-4bfe-a221-625a2e76f2fb
-- title:
--   LLL: card nbr two one le D21
-- statement:
--   A type-two event has at most `D21` type-one neighbours (Section 10.1).
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/BlockSpectralSensitivity/LLL/GateExists.lean#L707-L727
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/BlockSpectralSensitivity/LLL/GateExists.lean#L707-L727

module
public import Definitions.hex_ed.hex_c3.Def_LeanPool_BlockSpectralSensitivity_LLL_Obstruction
public import Definitions.hex_99.hex_65.Def_LeanPool_BlockSpectralSensitivity_Numerics_LLLBounds
public import Definitions.hex_1d.hex_7c.Def_LeanPool_BlockSpectralSensitivity_LLL_GateExists
set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open BSLambda.LLL
open Numerics Construction
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {r : ℕ} {Arc : ι → ι → Bool}

theorem BSLambda.LLL.card_nbr_two_one_le_D21 (hT : IsDRTournamentWith Arc 7005 3502)
    (S : {S : Finset ι // S.card = 9}) :
    ((nbr (badSupp (Arc := Arc)) (Sum.inr S)).filter fun j => badTy j = false).card
      ≤ D21 := by sorry

-- Prove2me | Theorems.hex_f0.hex_a6.Thm_GlobalTheory_T_upperParahoric_character_inv_eq_inv_det_block
-- name    : GlobalTheory.T.upperParahoric_character_inv_eq_inv_det_block
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:42:26.243436+00:00
-- url     : https://prove2.me/theorems/f0a627ec-c87c-5662-a7e8-6b019fd5b2c0
-- title:
--   T: upper Parahoric character inv eq inv det block
-- statement:
--   The T construction uses the upper Parahoric character inv eq inv det block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UpperParahoricCharacterInvEqInvDetBlockStatement.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UpperParahoricCharacterInvEqInvDetBlockStatement.lean#L12-L16

import Mathlib
import Definitions.hex_e0.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpperParahoricCharacterInvEqInvDetBlock
import Mathlib
import Definitions.hex_4a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemParLevOfQ
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_86.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpperParahoricCharacterInvEqInvDetBlockStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.upperParahoric_character_inv_eq_inv_det_block : ∀ {κ K : Type} [CommRing κ] [Field K] {a n r b : ℕ} (h : a = n) (hn : n = r + b) (y : GL (Fin a) κ)
    (hy : y ∈ Formalism.L2.DIV.blockTri (Formalism.L2.DIV.blk2 r)) (χ : κˣ →* Kˣ)
    (hz : (LiftBrg.castGL h y)⁻¹ * 1 ∈ Formalism.L2.Col.HQ κ n r b),
    Formalism.L2.Col.lamQ χ n r b ⟨_, hz⟩ = (χ (Formalism.L2.DIV.dBlk (Formalism.L2.DIV.blk2 r) 1 y))⁻¹ := by sorry

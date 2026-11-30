-- Prove2me | Theorems.hex_dd.hex_5c.Thm_GlobalTheory_CompanionTheory_CTFin_conj_block_map
-- name    : GlobalTheory.CompanionTheory.CTFin.conj_block_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:08:55.136604+00:00
-- url     : https://prove2.me/theorems/dd5cb9f5-841f-5eb4-b1f2-ebe102b22fc6
-- title:
--   CTFin: conj block map
-- statement:
--   The CTFin construction uses the conj block map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermLeviParabolicFormula.lean#L139-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermLeviParabolicFormula.lean#L139-L149

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_56.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspidalLieActionOfIsCuspForm
import Definitions.hex_b8.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable
import Definitions.hex_e7.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermLeviParabolicFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin
variable {a r : ℕ} {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.CTFin.conj_block_map {S : Type} [CommRing S] (f : R →+* S) (B C : Matrix (Fin a) (Fin a) R)
    (q : BlockIx a r → R) :
    upperRightBlockConj (B.map f) (C.map f) (fun p => f (q p)) = fun p => f (upperRightBlockConj B C q p) := by sorry

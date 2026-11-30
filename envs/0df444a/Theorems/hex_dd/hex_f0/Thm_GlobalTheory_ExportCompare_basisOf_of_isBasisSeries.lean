-- Prove2me | Theorems.hex_dd.hex_f0.Thm_GlobalTheory_ExportCompare_basisOf_of_isBasisSeries
-- name    : GlobalTheory.ExportCompare.basisOf_of_isBasisSeries
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:07:01.973926+00:00
-- url     : https://prove2.me/theorems/ddf0a817-cd64-5341-86a8-e4a0b5488034
-- title:
--   Export Compare: basis Of of is Basis Series
-- statement:
--   The Export Compare construction uses the basis Of of is Basis Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GoodPartMemBasisSeries.lean#L557-L577
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GoodPartMemBasisSeries.lean#L557-L577

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_c9.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ToricLatticeDenominators
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  (Y : NExp D.R D.host D.what₂ D.LL0 N X) (i : X.Tw) (j : ℕ) (b : Bool)
variable (E : Formalism.MainNotions.IntegralHeckeForms.ExpDat Y)
open Classical

theorem GlobalTheory.ExportCompare.basisOf_of_isBasisSeries (hE : E.Dat0 i j b = Set.univ) {n : ℕ} (d : Fin n → Y.Dat i j b)
    (h : ToricLatticeDenominators.IsBasisSeries Y i j b d) :
    Formalism.MainNotions.IntegralHeckeForms.FullRk Y E i j b (Formalism.MainNotions.IntegralHeckeForms.SgJ Y E i j b) ∧
      Formalism.MainNotions.IntegralHeckeForms.BasisOf Y i j b (Formalism.MainNotions.IntegralHeckeForms.SgJ Y E i j b) (Finset.univ.image d) := by sorry

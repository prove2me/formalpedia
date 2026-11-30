-- Prove2me | Theorems.hex_ec.hex_d5.Thm_P2M_GlobalTheory_SelmerFlat_pushKO_comp__67239b15604e
-- name    : P2M_GlobalTheory_SelmerFlat_pushKO_comp__67239b15604e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:09:56.21499+00:00
-- url     : https://prove2.me/theorems/ecd59706-d590-56d7-92c2-4988157c9663
-- title:
--   P2 M Global Theory Selmer Flat push KO comp  67239b15604e: P2 M Global Theory Selmer Flat push KO comp  67239b15604e
-- statement:
--   The P2 M Global Theory Selmer Flat push KO comp  67239b15604e construction uses the P2 M Global Theory Selmer Flat push KO comp  67239b15604e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TypeChangeInjectiveCoefficients.lean#L439-L445
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TypeChangeInjectiveCoefficients.lean#L439-L445

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TypeChangeInjectiveCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerFlat
variable {O O' : Type} [CommRing O] [IsDomain O] [CommRing O'] [IsDomain O']

theorem P2M_GlobalTheory_SelmerFlat_pushKO_comp__67239b15604e {O₀ : Type} [CommRing O₀] [IsDomain O₀] (f : O₀ →+* O) (hf : Function.Injective f)
    (g : O →+* O') (hg : Function.Injective g) {k : ℕ} (x : KOG O₀ k) :
    pushKO (g.comp f) (hg.comp hf) k x = pushKO g hg k (pushKO f hf k x) := by sorry

alias «GlobalTheory».«SelmerFlat».«pushKO_comp'» := P2M_GlobalTheory_SelmerFlat_pushKO_comp__67239b15604e

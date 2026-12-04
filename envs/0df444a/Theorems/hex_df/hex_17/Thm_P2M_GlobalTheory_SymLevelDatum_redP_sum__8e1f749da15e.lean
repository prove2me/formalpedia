-- Prove2me | Theorems.hex_df.hex_17.Thm_P2M_GlobalTheory_SymLevelDatum_redP_sum__8e1f749da15e
-- name    : P2M_GlobalTheory_SymLevelDatum_redP_sum__8e1f749da15e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:51:12.626501+00:00
-- url     : https://prove2.me/theorems/df179f09-d0d0-5683-ad5c-9fa779e18fce
-- title:
--   P2 M Global Theory Sym Level Datum red P sum  8e1f749da15e: P2 M Global Theory Sym Level Datum red P sum  8e1f749da15e
-- statement:
--   The P2 M Global Theory Sym Level Datum red P sum  8e1f749da15e construction uses the P2 M Global Theory Sym Level Datum red P sum  8e1f749da15e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricLevelTypePrimeDatumLocallySmall.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricLevelTypePrimeDatumLocallySmall.lean#L23-L26

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOne
import Definitions.hex_c4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricLevelTypePrimeDatumLocallySmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory
open GlobalTheory.SymLevelDatum
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE GlobalTheory.RowTypeInv
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
omit [StarRing E]

theorem P2M_GlobalTheory_SymLevelDatum_redP_sum__8e1f749da15e {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, IntAt P (f i)) :
    redP P (∑ i ∈ s, f i) = ∑ i ∈ s, redP P (f i) := by sorry

alias «GlobalTheory».«SymLevelDatum».«redP_sum'» := P2M_GlobalTheory_SymLevelDatum_redP_sum__8e1f749da15e

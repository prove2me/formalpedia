-- Prove2me | Theorems.hex_de.hex_5c.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_span_aug
-- name    : PositivityTheory.Xgn.LocallyFreeLatticeSpans.span_aug
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:57:51.747941+00:00
-- url     : https://prove2.me/theorems/de5c76b1-e5a7-5a09-9b3e-0f57cce15885
-- title:
--   Locally Free Lattice Spans: span aug
-- statement:
--   The Locally Free Lattice Spans construction uses the span aug property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/CharacterDataBaseChange.lean#L266-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/CharacterDataBaseChange.lean#L266-L290

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_4c.hex_0d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharacterDataBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LocallyFreeLatticeSpans
open PositivityTheory.Xgn.A_graph_restrict_bc

theorem PositivityTheory.Xgn.LocallyFreeLatticeSpans.span_aug {o Ω C : Type} [CommRing o] [Field Ω] [Field C] [Algebra o C] [Algebra Ω C]
    (RC : Subalgebra o C) {ι : Type} (x₀ : ι) (M : AddSubgroup (ι → Ω))
    (hM : ∀ g ∈ M, aug Ω x₀ g ∈ M) (x : ι → C) :
    x ∈ spanOver RC (bcMap Ω C ι '' {g | g ∈ M ∧ g x₀ = 0}) ↔
      x ∈ spanOver RC (bcMap Ω C ι '' M) ∧ x x₀ = 0 := by sorry
